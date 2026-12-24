/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Stabilizer
public import TauCeti.Geometry.Manifold.Instances.OnePoint.UnitTangent
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The Möbius isometries of the round Riemann sphere

The round metric of the Riemann sphere {lean}`OnePoint ℂ` is $`4\pi` times its Fubini–Study metric
$`g_{FS}(a, b) = \omega_{FS}(a, i b)` ({name}`OnePoint.inner_mfderiv_diffeomorphSphere`), where
$`\omega_{FS}` ({name}`OnePoint.fubiniStudyForm`) is the Fubini–Study form of total area one
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere")}`OnePoint.measure_fubiniStudyForm_univ`).
This file shows that the Möbius transformations of $`\operatorname{PSL}(2, \mathbb{C})` which are
isometries of this metric are exactly those of the projective special unitary group
$`\operatorname{PSU}(2)`, the image of $`\operatorname{SU}(2)` under
{name}`Matrix.specialUnitaryGroup.toPSL`:

* $`g` preserves the Fubini–Study metric exactly when $`g \in \operatorname{PSU}(2)`
  ({forward}`OnePoint.forall_eval₂_fubiniStudyForm_mfderiv_smul_I_mul_iff_mem_range_toPSL`);
* equivalently, the tangent map of $`g` sends the round unit tangent bundle
  ({name}`OnePoint.roundUnitTangentBundle`) into itself exactly when $`g \in \operatorname{PSU}(2)`
  ({forward}`OnePoint.mapsTo_tangentMap_smul_roundUnitTangentBundle_iff_mem_range_toPSL`).

So $`\operatorname{PSU}(2)` is the isometry subgroup of $`\operatorname{PSL}(2, \mathbb{C})` for the
round metric, as it is the stabilizer of the area form $`\omega_{FS}`
({name}`OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_mem_range_toPSL`). Combined with the
simply transitive action of $`\operatorname{PSU}(2)` on the round unit tangent bundle
({name}`OnePoint.existsUnique_tangentMap_smul_eq`), this pins down the rotations of the Riemann
sphere inside $`\operatorname{PSL}(2, \mathbb{C})`.

The proof compares conformal factors. A Möbius transformation is holomorphic, so its real derivative
at $`x` is multiplication by a complex number $`\lambda`
({name}`MDifferentiableAt.mfderiv_modelWithCornersSelf_smul`). In the preferred chart at $`x` the
Fubini–Study form is $`\rho(c) \operatorname{Im}(\overline{v} \cdot w)`
({name}`OnePoint.eval₂_fubiniStudyForm`), so its pullback by $`g` at $`x` is
$`\rho(c') |\lambda|^2 \operatorname{Im}(\overline{v} \cdot w)`, where $`c'` is the chart coordinate
of $`g(x)`, and the pulled back metric is
$`\rho(c') |\lambda|^2 \operatorname{Re}(\overline{v} \cdot w)`. Preserving the metric, preserving
the round unit vectors, and preserving the form each amount to the same equation
$`\rho(c') |\lambda|^2 = \rho(c)` at every point, since $`\rho > 0`.

A dilation $`z \mapsto a z` illustrates this: it fixes $`0` and $`\infty`, so it lies in the
stabilizer of $`\infty`, and it is a rotation of the round sphere exactly when $`|a| = 1`
({forward}`OnePoint.mapsTo_tangentMap_pslFixingZeroInftyContinuousMulEquiv_symm_smul_iff`). Thus the
rotation $`z \mapsto e^{i\theta} z` is an isometry, while $`z \mapsto 2 z` is not, although both fix
$`0` and $`\infty`.

## Main results

* {forward}`OnePoint.forall_eval₂_fubiniStudyForm_mfderiv_smul_I_mul_iff_mem_range_toPSL`: the
  Möbius isometries of the Fubini–Study metric are the elements of $`\operatorname{PSU}(2)`.
* {forward}`OnePoint.mapsTo_tangentMap_smul_roundUnitTangentBundle_iff_mem_range_toPSL`: the Möbius
  transformations preserving the round unit tangent bundle are the elements of
  $`\operatorname{PSU}(2)`.
* {forward}`OnePoint.pslFixingZeroInftyContinuousMulEquiv_symm_mem_range_toPSL_iff` and
  {forward}`OnePoint.mapsTo_tangentMap_pslFixingZeroInftyContinuousMulEquiv_symm_smul_iff`: the
  dilation $`z \mapsto a z` lies in $`\operatorname{PSU}(2)`, equivalently is a round isometry,
  exactly when $`|a| = 1`.

## References

* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, Chapter 4 (complex Möbius transformations and the unitary subgroup).
* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0,
  Section 2 (the Fubini–Study metric and its invariance under the unitary group).
-/

public section

open Matrix Set ComplexConjugate TauCeti
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace OnePoint

variable (g : PSL(2, ℂ))

/-! ### The conformal factor of a Möbius transformation -/

/-- The value on $`1` of the real derivative of a Möbius transformation at {lean}`x`, a complex
number. -/
private noncomputable def derivFactor (x : OnePoint ℂ) : ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x (1 : ℂ)

/-- The real derivative of a Möbius transformation at {lean}`x` is multiplication by its value on
$`1`, since a Möbius transformation is holomorphic. -/
private theorem mfderiv_smul_apply_eq_mul (x : OnePoint ℂ) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x v = v * derivFactor g x := by
  have hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x :=
    (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) g).mdifferentiableAt (by simp)
  have h := hg.mfderiv_modelWithCornersSelf_smul ℝ v (1 : ℂ)
  rw [smul_eq_mul, mul_one] at h
  exact h

/-- Multiplying both vectors by the derivative $`\lambda` of a Möbius transformation at {lean}`x`
multiplies {lean}`conj v * w` by $`\overline{\lambda} \cdot \lambda = |\lambda|^2`. -/
private theorem conj_mul_derivFactor_mul_mul_derivFactor (x : OnePoint ℂ) (v w : ℂ) :
    conj (v * derivFactor g x) * (w * derivFactor g x) =
      ((‖derivFactor g x‖ ^ 2 : ℝ) : ℂ) * (conj v * w) := by
  rw [map_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- The equation $`\rho(c') |\lambda|^2 = \rho(c)` at {lean}`x`, for $`\lambda` the derivative of
{lean}`g` at {lean}`x` and $`c`, $`c'` the chart coordinates of {lean}`x` and $`g(x)`: the conformal
factor of {lean}`g` for the Fubini–Study metric is $`1` at {lean}`x`. -/
private def ConformalAt (x : OnePoint ℂ) : Prop :=
  fubiniStudyDensity (chartAt ℂ (g • x) (g • x)) * ‖derivFactor g x‖ ^ 2 =
    fubiniStudyDensity (chartAt ℂ x x)

/-- The pullback of the Fubini–Study form by a Möbius transformation at {lean}`x` is
$`\rho(c') |\lambda|^2 \operatorname{Im}(\overline{v} \cdot w)`. -/
private theorem eval₂_mpullback_smul_fubiniStudyForm (x : OnePoint ℂ) (v w : ℂ) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (g • · : OnePoint ℂ → OnePoint ℂ) (contMDiff_const_smul g)
          fubiniStudyForm) x v w =
      fubiniStudyDensity (chartAt ℂ (g • x) (g • x)) * ‖derivFactor g x‖ ^ 2 *
        (conj v * w).im := by
  refine (SmoothForm.eval₂_mpullback _ _ _ x v w).trans ((eval₂_fubiniStudyForm _ _ _).trans ?_)
  rw [mfderiv_smul_apply_eq_mul, mfderiv_smul_apply_eq_mul,
    conj_mul_derivFactor_mul_mul_derivFactor, Complex.im_ofReal_mul, mul_assoc]

/-- The Fubini–Study metric at $`g(x)` on the images of {lean}`a` and {lean}`b` under the derivative
of {lean}`g` is $`\rho(c') |\lambda|^2 \operatorname{Re}(\overline{a} \cdot b)`. -/
private theorem eval₂_fubiniStudyForm_mfderiv_smul_I_mul (x : OnePoint ℂ) (a b : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm (g • x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x a)
        (Complex.I *
          (id (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x b) : ℂ)) =
      fubiniStudyDensity (chartAt ℂ (g • x) (g • x)) * ‖derivFactor g x‖ ^ 2 *
        (conj a * b).re := by
  refine (eval₂_fubiniStudyForm_I_mul _ _ _).trans ?_
  simp only [id_eq, mfderiv_smul_apply_eq_mul]
  rw [conj_mul_derivFactor_mul_mul_derivFactor, Complex.re_ofReal_mul, mul_assoc]

/-- The pullback of the Fubini–Study form by a Möbius transformation is $`\omega_{FS}` exactly when
its conformal factor is $`1` everywhere. -/
private theorem mpullback_smul_fubiniStudyForm_eq_self_iff_forall_conformalAt :
    SmoothForm.mpullback (g • · : OnePoint ℂ → OnePoint ℂ) (contMDiff_const_smul g)
        fubiniStudyForm = fubiniStudyForm ↔ ∀ x, ConformalAt g x := by
  rw [SmoothBundleForm.ext_eval₂_iff]
  refine ⟨fun h x ↦ ?_, fun h x v w ↦ ?_⟩
  · -- Evaluate both forms on the pair `1, i`, whose area `Im (conj 1 * i)` is `1`.
    have h1 := (eval₂_mpullback_smul_fubiniStudyForm g x 1 Complex.I).symm.trans
      ((h x (1 : ℂ) Complex.I).trans (eval₂_fubiniStudyForm x 1 Complex.I))
    simpa [ConformalAt] using h1
  · refine (eval₂_mpullback_smul_fubiniStudyForm g x v w).trans ?_
    rw [h x]
    exact (eval₂_fubiniStudyForm x v w).symm

/-- A Möbius transformation preserves the Fubini–Study metric exactly when its conformal factor is
$`1` everywhere. -/
private theorem forall_eval₂_mfderiv_smul_I_mul_iff_forall_conformalAt :
    (∀ (x : OnePoint ℂ) (a b : ℂ),
        SmoothBundleForm.eval₂ fubiniStudyForm (g • x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x a)
            (Complex.I *
              (id (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x b) : ℂ)) =
          SmoothBundleForm.eval₂ fubiniStudyForm x a (Complex.I * b)) ↔
      ∀ x, ConformalAt g x := by
  refine ⟨fun h x ↦ ?_, fun h x a b ↦ ?_⟩
  · -- Evaluate the metrics on the vector `1`, whose square norm `Re (conj 1 * 1)` is `1`.
    have h1 := (eval₂_fubiniStudyForm_mfderiv_smul_I_mul g x 1 1).symm.trans
      ((h x 1 1).trans (eval₂_fubiniStudyForm_I_mul x 1 1))
    simpa [ConformalAt] using h1
  · rw [eval₂_fubiniStudyForm_mfderiv_smul_I_mul, h x, eval₂_fubiniStudyForm_I_mul]

/-! ### The isometries are $`\operatorname{PSU}(2)` -/

/-- *The Möbius isometries of the Fubini–Study metric are $`\operatorname{PSU}(2)`.* An element
{lean}`g` of $`\operatorname{PSL}(2, \mathbb{C})` preserves the Fubini–Study metric
$`g_{FS}(a, b) = \omega_{FS}(a, i b)` of the Riemann sphere, and hence its round metric
$`4\pi g_{FS}`, exactly when {lean}`g` lies in the projective special unitary group
$`\operatorname{PSU}(2)`, the image of $`\operatorname{SU}(2)`. -/
theorem forall_eval₂_fubiniStudyForm_mfderiv_smul_I_mul_iff_mem_range_toPSL :
    (∀ (x : OnePoint ℂ) (a b : ℂ),
        SmoothBundleForm.eval₂ fubiniStudyForm (g • x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x a)
            (Complex.I *
              (id (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) x b) : ℂ)) =
          SmoothBundleForm.eval₂ fubiniStudyForm x a (Complex.I * b)) ↔
      g ∈ (specialUnitaryGroup.toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range := by
  rw [forall_eval₂_mfderiv_smul_I_mul_iff_forall_conformalAt,
    ← mpullback_smul_fubiniStudyForm_eq_self_iff_forall_conformalAt,
    mpullback_smul_fubiniStudyForm_eq_self_iff_mem_range_toPSL]

/-- *The Möbius transformations preserving the round unit tangent bundle are
$`\operatorname{PSU}(2)`.* The tangent map of the Möbius transformation of
$`g \in \operatorname{PSL}(2, \mathbb{C})` sends the unit tangent vectors of the round metric of the
Riemann sphere to unit tangent vectors exactly when {lean}`g` lies in $`\operatorname{PSU}(2)`, the
image of $`\operatorname{SU}(2)`. -/
theorem mapsTo_tangentMap_smul_roundUnitTangentBundle_iff_mem_range_toPSL :
    MapsTo (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ))
        roundUnitTangentBundle roundUnitTangentBundle ↔
      g ∈ (specialUnitaryGroup.toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← mpullback_smul_fubiniStudyForm_eq_self_iff_mem_range_toPSL,
      mpullback_smul_fubiniStudyForm_eq_self_iff_forall_conformalAt]
    intro x
    -- Test `h` on the round unit vector `r` at `x`, a positive real multiple of `1`.
    have hρ : 0 < 4 * Real.pi * fubiniStudyDensity (chartAt ℂ x x) := by
      have := fubiniStudyDensity_pos (chartAt ℂ x x)
      positivity
    set r : ℝ := (Real.sqrt (4 * Real.pi * fubiniStudyDensity (chartAt ℂ x x)))⁻¹
    have hr : 4 * Real.pi * (fubiniStudyDensity (chartAt ℂ x x) * r ^ 2) = 1 := by
      rw [← mul_assoc, inv_pow, Real.sq_sqrt hρ.le, mul_inv_cancel₀ hρ.ne']
    have hp : (⟨x, (r : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ)) ∈ roundUnitTangentBundle := by
      refine (mem_roundUnitTangentBundle_iff _).2 ((congrArg _ ?_).trans hr)
      refine (eval₂_fubiniStudyForm_I_mul x (r : ℂ) (r : ℂ)).trans ?_
      simp [← Complex.ofReal_mul, sq]
    -- The image of `r` is a round unit vector at `g x`: `4π ρ(c') |λ|² r² = 1`.
    have hq : 4 * Real.pi * (fubiniStudyDensity (chartAt ℂ (g • x) (g • x)) *
        ‖derivFactor g x‖ ^ 2 * r ^ 2) = 1 := by
      refine (congrArg _ ?_).symm.trans ((mem_roundUnitTangentBundle_iff _).1 (h hp))
      refine (eval₂_fubiniStudyForm_mfderiv_smul_I_mul g x (r : ℂ) (r : ℂ)).trans ?_
      simp [← Complex.ofReal_mul, sq]
    have hr0 : 4 * Real.pi * r ^ 2 ≠ 0 := by
      have : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hρ).ne'
      positivity
    refine mul_left_cancel₀ hr0 ?_
    linear_combination hq - hr
  · rintro ⟨U, rfl⟩ p hp
    exact tangentMap_toPSL_smul_mem_roundUnitTangentBundle U hp

/-! ### Dilations -/

/-- *A dilation is a rotation exactly when it has modulus one.* The element of
$`\operatorname{PSL}(2, \mathbb{C})` acting as the dilation $`z \mapsto a z`, which fixes $`0` and
$`\infty`, lies in $`\operatorname{PSU}(2)` exactly when $`|a| = 1`. -/
theorem pslFixingZeroInftyContinuousMulEquiv_symm_mem_range_toPSL_iff (a : ℂˣ) :
    ((pslFixingZeroInftyContinuousMulEquiv ℂ).symm a : PSL(2, ℂ)) ∈
        (specialUnitaryGroup.toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range ↔
      ‖(a : ℂ)‖ = 1 := by
  -- Write `a = k²` and compare with the class of the diagonal matrix `diag(k, k⁻¹)`.
  obtain ⟨k, rfl⟩ := TauCeti.IsAlgClosed.exists_sq_eq_units a
  let D : SL(2, ℂ) := ⟨!![(k : ℂ), 0; 0, ((k⁻¹ : ℂˣ) : ℂ)], by simp [det_fin_two]⟩
  have hD : ((pslFixingZeroInftyContinuousMulEquiv ℂ).symm (k ^ 2) : PSL(2, ℂ)) = D := by
    refine eq_of_smul_eq_smul (α := OnePoint ℂ) fun y ↦ ?_
    induction y using OnePoint.rec with
    | infty =>
      rw [(mem_fixingSubgroup_iff _).1
          ((pslFixingZeroInftyContinuousMulEquiv ℂ).symm (k ^ 2)).property ∞ (by simp),
        pslMk_smul, eq_comm, smul_infty_eq_self_iff, SpecialLinearGroup.coe_GL_coe_matrix]
      simp [D]
    | coe z =>
      rw [pslFixingZeroInftyContinuousMulEquiv_symm_smul_coe, pslMk_smul, smul_some_eq_ite,
        SpecialLinearGroup.coe_GL_coe_matrix]
      simp [D, div_eq_mul_inv, sq]
      ring
  have hk : ‖((k ^ 2 : ℂˣ) : ℂ)‖ = 1 ↔ conj (k : ℂ) * k = 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_eq_one]
  rw [hD, specialUnitaryGroup.mk_mem_range_toPSL_iff, mem_unitaryGroup_iff', hk]
  refine ⟨fun h ↦ by simpa [D, Matrix.mul_apply] using congrFun (congrFun h 0) 0, fun h ↦ ?_⟩
  -- The second diagonal entry is `conj k⁻¹ * k⁻¹ = (conj k * k)⁻¹ = 1`.
  have h' : (conj (k : ℂ))⁻¹ * (k : ℂ)⁻¹ = 1 := by
    rw [← mul_inv, h, inv_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, h, h']

/-- *$`z \mapsto a z` is a round isometry exactly when $`|a| = 1`.* The tangent map of the dilation
$`z \mapsto a z` of the Riemann sphere preserves its round unit tangent bundle exactly when
$`|a| = 1`: the rotation $`z \mapsto e^{i\theta} z` does, while $`z \mapsto 2 z`, which also fixes
$`0` and $`\infty`, does not. -/
theorem mapsTo_tangentMap_pslFixingZeroInftyContinuousMulEquiv_symm_smul_iff (a : ℂˣ) :
    MapsTo (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (((pslFixingZeroInftyContinuousMulEquiv ℂ).symm a : PSL(2, ℂ)) • · :
          OnePoint ℂ → OnePoint ℂ))
        roundUnitTangentBundle roundUnitTangentBundle ↔
      ‖(a : ℂ)‖ = 1 := by
  rw [mapsTo_tangentMap_smul_roundUnitTangentBundle_iff_mem_range_toPSL,
    pslFixingZeroInftyContinuousMulEquiv_symm_mem_range_toPSL_iff]

end OnePoint
