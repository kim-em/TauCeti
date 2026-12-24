/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Normed.Group.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# The model geometry $`\widetilde{\operatorname{SL}_2\mathbb{R}}`

The model geometry $`\widetilde{\operatorname{SL}_2\mathbb{R}}` of Thurston's eight
three-dimensional geometries is the universal cover of the unit tangent bundle of the hyperbolic
plane, with its natural (Sasaki) metric. Its isometry group is four-dimensional and contains the
universal cover of $`\operatorname{PSL}_2\mathbb{R}`, acting by left translations, whence the name.

This file models it on $`\mathbb{R}^3` with coordinates $`(x, y, z)`. The pair $`(x, y)` is the
point $`x + i e^y` of the upper half-plane, so that $`e^{-2y} dx^2 + dy^2` is the hyperbolic metric
in horocyclic coordinates, and {forward (full := TauCeti.SL2Tilde.z)}`z` is an angle coordinate on
the fibre, unwound to a real line. In the orthonormal frame $`e_1 = e^y \partial_x`,
$`e_2 = \partial_y` of the hyperbolic plane, with dual coframe $`\theta_1 = e^{-y} dx`,
$`\theta_2 = dy`, one has $`d\theta_1 = \theta_1 \land \theta_2` and $`d\theta_2 = 0`, so the
Levi-Civita connection is $`\nabla e_1 = \theta_1 \otimes e_2`,
$`\nabla e_2 = -\theta_1 \otimes e_1`. Along a curve $`\gamma`, the covariant derivative of the unit
vector $`\cos z e_1 + \sin z e_2` is therefore $`(z' + \theta_1(\gamma'))` times the unit vector
$`-\sin z e_1 + \cos z e_2`. The Sasaki metric of the unit tangent bundle, in which the horizontal
part projects isometrically and the vertical part is measured by this covariant derivative, is thus
$`\theta_1^2 + \theta_2^2 + (dz + \theta_1)^2`. So $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is
$`\mathbb{R}^3` with the Riemannian metric $`e^{-2y} dx^2 + dy^2 + (dz + e^{-y} dx)^2`. The
connection form has nonzero exterior derivative, $`d(e^{-y} dx) = e^{-y} dx \land dy`, the area form
of the hyperbolic plane, which is what distinguishes this twisted metric from the product metric of
$`\mathbb{H}^2 \times \mathbb{R}`.

The orientation-preserving affine maps $`x \mapsto e^s x + a` of the boundary line of the upper
half-plane, together with the translations of the fibre, act by the isometries
$`(x, y, z) \mapsto (e^s x + a, y + s, z + c)`. These form a three-dimensional group acting simply
transitively, so $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is a homogeneous Riemannian manifold.

## Main definitions

* {forward}`TauCeti.SL2Tilde`: the model geometry $`\widetilde{\operatorname{SL}_2\mathbb{R}}`, with
  the coordinate equivalence {forward (full := TauCeti.SL2Tilde.toProd)}`SL2Tilde.toProd` to
  $`\mathbb{R}^3` and the coordinates {forward (full := TauCeti.SL2Tilde.x)}`SL2Tilde.x`,
  {forward (full := TauCeti.SL2Tilde.y)}`SL2Tilde.y`,
  {forward (full := TauCeti.SL2Tilde.z)}`SL2Tilde.z`.
* {forward}`TauCeti.SL2Tilde.riemannianMetric`: the analytic metric
  $`e^{-2y} dx^2 + dy^2 + (dz + e^{-y} dx)^2`, which is the {name}`Bundle.RiemannianBundle` instance
  of {forward (full := TauCeti.SL2Tilde)}`SL2Tilde`.
* {forward_lean}`TauCeti.SL2Tilde.translate a s c`: the isometry
  $`(x, y, z) \mapsto (e^s x + a, y + s, z + c)`.

## Main results

* {forward}`TauCeti.SL2Tilde.inner_def`: the inner product of two tangent vectors at a point with
  second coordinate {forward (full := TauCeti.SL2Tilde.y)}`y` is
  $`e^{-2y} v_1 w_1 + v_2 w_2 + (v_3 + e^{-y} v_1) (w_3 + e^{-y} w_1)`.
* {forward}`TauCeti.SL2Tilde.translate_mul_translate`: the isometries
  {forward_lean (ns := TauCeti.SL2Tilde)}`translate a s c` compose as the group
  $`\operatorname{Aff}^+(\mathbb{R}) \times \mathbb{R}`, and
  {forward}`TauCeti.SL2Tilde.translate_inj` says distinct parameters give distinct isometries.
* {forward}`TauCeti.SL2Tilde.isPretransitive_isom`: the isometry group of
  $`\widetilde{\operatorname{SL}_2\mathbb{R}}` acts transitively on it.
* {forward}`TauCeti.SL2Tilde.contMDiff_iff_contDiff_toProd_conj` and
  {forward}`TauCeti.SL2Tilde.fderiv_toProd_conj_apply`: the smoothness and the derivative of a
  self-map $`f` of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` read off its expression
  {forward_lean (ns := TauCeti.SL2Tilde)}`toProd.conj f` in the global coordinates.

## References

* W. P. Thurston, _Three-Dimensional Geometry and Topology, Vol. 1_, Princeton (1997), §3.8
  (the eight model geometries).
* P. Scott, _The geometries of 3-manifolds_, Bull. London Math. Soc. 15 (1983) 401–487, §4 (the
  geometry $`\widetilde{\operatorname{SL}_2\mathbb{R}}` as the unit tangent bundle of the hyperbolic
  plane).
* The formal structure of this file (the coordinate type synonym, its charts, the metric built with
  {name}`TauCeti.coerciveRiemannianMetric`, the explicit isometries and the transitivity instance)
  follows {module -checked}`TauCeti.Geometry.Manifold.Riemannian.Sol.Basic`.
-/

public section

open Bundle Manifold Real
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-- Thurston's model geometry $`\widetilde{\operatorname{SL}_2\mathbb{R}}`: the space
$`\mathbb{R}^3`, with coordinates $`(x, y, z)`, carrying the Riemannian metric
$`e^{-2y} dx^2 + dy^2 + (dz + e^{-y} dx)^2` of the universal cover of the unit tangent bundle of the
hyperbolic plane. -/
def SL2Tilde : Type := ℝ × ℝ × ℝ

namespace SL2Tilde

/-- The coordinates $`(x, y, z)` of a point of {name}`SL2Tilde`, as an equivalence with
$`\mathbb{R}^3`. -/
def toProd : SL2Tilde ≃ ℝ × ℝ × ℝ := Equiv.refl _

/- `SL2Tilde` is a type synonym for `ℝ × ℝ × ℝ`, so that it can carry its own `RiemannianBundle`
instance. Its topology and charts are those of `ℝ × ℝ × ℝ`. -/

instance : TopologicalSpace SL2Tilde := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))

instance : T2Space SL2Tilde := inferInstanceAs (T2Space (ℝ × ℝ × ℝ))

/-- The model $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is contractible, with its global real
three-space coordinates. -/
instance : ContractibleSpace SL2Tilde := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ))

instance : ChartedSpace (ℝ × ℝ × ℝ) SL2Tilde :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ω SL2Tilde :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ))

/-- The point of {name}`SL2Tilde` with coordinates $`(x, y, z)`. -/
def mk (x y z : ℝ) : SL2Tilde := toProd.symm (x, y, z)

/-- The first coordinate of a point of {name}`SL2Tilde`, the horizontal coordinate of its image in
the upper half-plane. -/
def x (p : SL2Tilde) : ℝ := (toProd p).1

/-- The second coordinate of a point of {name}`SL2Tilde`, the logarithm of the height of its image
in the upper half-plane. -/
def y (p : SL2Tilde) : ℝ := (toProd p).2.1

/-- The third coordinate of a point of {name}`SL2Tilde`, the fibre coordinate. -/
def z (p : SL2Tilde) : ℝ := (toProd p).2.2

@[simp] theorem x_mk (a b c : ℝ) : (mk a b c).x = a := (rfl)

@[simp] theorem y_mk (a b c : ℝ) : (mk a b c).y = b := (rfl)

@[simp] theorem z_mk (a b c : ℝ) : (mk a b c).z = c := (rfl)

@[simp] theorem toProd_mk (a b c : ℝ) : toProd (mk a b c) = (a, b, c) := (rfl)

@[simp] theorem x_toProd_symm (r : ℝ × ℝ × ℝ) : (toProd.symm r).x = r.1 := (rfl)

@[simp] theorem y_toProd_symm (r : ℝ × ℝ × ℝ) : (toProd.symm r).y = r.2.1 := (rfl)

@[simp] theorem z_toProd_symm (r : ℝ × ℝ × ℝ) : (toProd.symm r).z = r.2.2 := (rfl)

@[simp] theorem fst_toProd (p : SL2Tilde) : (toProd p).1 = p.x := (rfl)

@[simp] theorem fst_snd_toProd (p : SL2Tilde) : (toProd p).2.1 = p.y := (rfl)

@[simp] theorem snd_snd_toProd (p : SL2Tilde) : (toProd p).2.2 = p.z := (rfl)

/-- A point of {name}`SL2Tilde` is determined by its coordinates. -/
@[ext]
theorem ext {p q : SL2Tilde} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q :=
  toProd.injective (Prod.ext hx (Prod.ext hy hz))

@[simp]
theorem mk_x_y_z (p : SL2Tilde) : mk p.x p.y p.z = p := (rfl)

/-- The global horocyclic coordinates as a smooth diffeomorphism. -/
def toProdDiffeomorph : SL2Tilde ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯
    ℝ × ℝ × ℝ where
  toEquiv := toProd
  contMDiff_toFun := contDiff_id.contMDiff
  contMDiff_invFun := contDiff_id.contMDiff

/-- The coordinate diffeomorphism has the existing coordinate map as its forward map. -/
@[simp] theorem coe_toProdDiffeomorph : ⇑toProdDiffeomorph = toProd := (rfl)

/-- Inverse global coordinates agree with the inverse coordinate equivalence. -/
@[simp] theorem coe_toProdDiffeomorph_symm : ⇑toProdDiffeomorph.symm = toProd.symm := (rfl)

/-- The differential of global coordinates reads the tangent vector in the model space. -/
@[simp] theorem mfderiv_toProd_apply (p : SL2Tilde)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd p v =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v :=
  congrArg (fun L => L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

/-- The differential of inverse global coordinates retains the model vector. -/
@[simp] theorem tangentSpaceCastModel_mfderiv_toProd_symm (r : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) r) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm r)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd.symm r v) = v :=
  congrArg (fun L => L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

/-! ### The metric -/

/-- The coordinate functional {name}`x`. -/
private def xL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- The coordinate functional {name}`y`. -/
private def yL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The coordinate functional {name}`z`. -/
private def zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The bilinear form $`e^{-2t} dx^2 + dy^2 + (dz + e^{-t} dx)^2` on $`\mathbb{R}^3`. -/
private def form (t : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (exp (-2 * t) • xL).smulRight xL + yL.smulRight yL +
    (zL + exp (-t) • xL).smulRight (zL + exp (-t) • xL)

private theorem form_apply (t : ℝ) (v w : ℝ × ℝ × ℝ) :
    form t v w = exp (-2 * t) * v.1 * w.1 + v.2.1 * w.2.1 +
      (v.2.2 + exp (-t) * v.1) * (w.2.2 + exp (-t) * w.1) := by
  simp [form, xL, yL, zL]
  ring

private theorem contDiff_form : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ ↦ form r.2.1 := by
  have hy : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ ↦ r.2.1 := yL.contDiff
  have h : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ ↦ zL + exp (-r.2.1) • xL :=
    contDiff_const.add (hy.neg.exp.smul_const _)
  unfold form
  exact ((((contDiff_const.mul hy).exp.smul_const _).smulRight contDiff_const).add
    contDiff_const).add (h.smulRight h)

private theorem isCoercive_form (t : ℝ) : IsCoercive (form t) := by
  refine ⟨exp (-2 * |t|) / 3, by positivity, fun v ↦ ?_⟩
  have h₁ : exp (-2 * |t|) ≤ exp (-2 * t) := exp_le_exp.2 (by linarith [le_abs_self t])
  have h₂ : exp (-2 * |t|) ≤ 1 := exp_le_one_iff.2 (by linarith [abs_nonneg t])
  have h₃ : exp (-2 * t) = exp (-t) * exp (-t) := by rw [← exp_add]; ring_nf
  have hv' := v.norm_mul_self_le_sq_add_sq_add_sq
  -- With `u = e^{-t} v₁`, the form is `u² + v₂² + (v₃ + u)²`, which is at least
  -- `(u² + v₂² + v₃²) / 3` because `5 u² + 6 u v₃ + 2 v₃² ≥ 0`.
  have key : (exp (-2 * t) * v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 3 ≤ form t v v := by
    rw [form_apply, h₃]
    linarith [sq_nonneg (5 * (exp (-t) * v.1) + 3 * v.2.2), sq_nonneg v.2.2, sq_nonneg v.2.1]
  calc exp (-2 * |t|) / 3 * ‖v‖ * ‖v‖
      = exp (-2 * |t|) / 3 * (‖v‖ * ‖v‖) := by ring
    _ ≤ exp (-2 * |t|) / 3 * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hv' (by positivity)
    _ ≤ (exp (-2 * t) * v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 3 := by
        linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg v.1),
          mul_le_mul_of_nonneg_right h₂ (sq_nonneg v.2.1),
          mul_le_mul_of_nonneg_right h₂ (sq_nonneg v.2.2)]
    _ ≤ form t v v := key

/-- The analytic Riemannian metric $`e^{-2y} dx^2 + dy^2 + (dz + e^{-y} dx)^2` of
$`\widetilde{\operatorname{SL}_2\mathbb{R}}`: the metric {name}`coerciveRiemannianMetric` of
$`\mathbb{R} \times \mathbb{R} \times \mathbb{R}` for this field of bilinear forms, read on the type
synonym {name}`SL2Tilde`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ)
      (fun p : SL2Tilde ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  coerciveRiemannianMetric (fun r : ℝ × ℝ × ℝ ↦ form r.2.1) contDiff_form
    (fun r v w ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form r.2.1

/-- The metric of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` at {lean}`p` is
$`e^{-2y} v_1 w_1 + v_2 w_2 + (v_3 + e^{-y} v_1) (w_3 + e^{-y} w_1)`, where {name}`y` is the second
coordinate of {lean}`p` and the tangent vectors are read in the model space $`\mathbb{R}^3`. -/
@[simp]
theorem riemannianMetric_inner (p : SL2Tilde) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    riemannianMetric.inner p v w =
      exp (-2 * p.y) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1 +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.1 +
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 +
            exp (-p.y) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1) *
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.2 +
            exp (-p.y) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1) :=
  (coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v w).trans (form_apply _ _ _)

/-- {name}`SL2Tilde` carries the metric $`e^{-2y} dx^2 + dy^2 + (dz + e^{-y} dx)^2`. -/
instance : RiemannianBundle (fun p : SL2Tilde ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- The metric of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is analytic. -/
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ)
    (fun p : SL2Tilde ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- The metric of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is continuous, as the Riemannian
volume construction requires. -/
instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ)
    (fun p : SL2Tilde ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The inner product of two tangent vectors {lean}`v`, {lean}`w` at a point {lean}`p` of
$`\widetilde{\operatorname{SL}_2\mathbb{R}}` is
$`e^{-2y} v_1 w_1 + v_2 w_2 + (v_3 + e^{-y} v_1) (w_3 + e^{-y} w_1)`, where {name}`y` is the second
coordinate of {lean}`p`. -/
@[simp]
theorem inner_def (p : SL2Tilde) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    inner ℝ v w =
      exp (-2 * p.y) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1 +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.1 +
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 +
            exp (-p.y) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1) *
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.2 +
            exp (-p.y) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1) :=
  riemannianMetric_inner p v w

/-! ### A transitive family of isometries -/

/-- The map $`(x, y, z) \mapsto (e^s x + a, y + s, z + c)`. -/
private def translateFun (a s c : ℝ) (p : SL2Tilde) : SL2Tilde :=
  mk (exp s * p.x + a) (p.y + s) (p.z + c)

private theorem translateFun_translateFun_neg (a s c : ℝ) (p : SL2Tilde) :
    translateFun a s c (translateFun (-(exp (-s) * a)) (-s) (-c) p) = p := by
  ext <;> simp [translateFun, mul_add, ← mul_assoc, ← exp_add]

private theorem translateFun_neg_translateFun (a s c : ℝ) (p : SL2Tilde) :
    translateFun (-(exp (-s) * a)) (-s) (-c) (translateFun a s c p) = p := by
  ext <;> simp [translateFun, mul_add, ← mul_assoc, ← exp_add]

/-- The linear part $`(v_1, v_2, v_3) \mapsto (e^s v_1, v_2, v_3)` of {name}`translateFun` applied
to $`a`, $`s`, $`c`. -/
private def linearPart (s : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (exp s • xL).prod (yL.prod zL)

/-- In coordinates, {lean}`translateFun a s c` is the affine map with linear part
{lean}`linearPart s` and translation part $`(a, s, c)`. -/
private theorem translateFun_eq (a s c : ℝ) :
    translateFun a s c = toProd.symm ∘ (fun r ↦ linearPart s r + (a, s, c)) ∘ toProd := by
  funext p
  ext <;> simp [translateFun, linearPart, xL, yL, zL]

/- `SL2Tilde` has the charts of `ℝ × ℝ × ℝ` and `toProd` is the identity, so the two results
below are the corresponding statements about the affine map `r ↦ linearPart s r + (a, s, c)` of
`ℝ × ℝ × ℝ`. -/

private theorem contMDiff_translateFun {n : ℕ∞ω} (a s c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) n (translateFun a s c) := by
  rw [translateFun_eq]
  exact ((linearPart s).contDiff.add contDiff_const).contMDiff

private theorem hasMFDerivAt_translateFun (a s c : ℝ) (p : SL2Tilde) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (translateFun a s c) p (linearPart s) := by
  rw [translateFun_eq]
  exact ((linearPart s).hasFDerivAt.add_const (a, s, c)).hasMFDerivAt

/-- The differential of {lean}`translateFun a s c`, read in the model space, is
{lean}`linearPart s`. -/
private theorem tangentSpaceCastModel_mfderiv_translateFun (a s c : ℝ) (p : SL2Tilde)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (translateFun a s c p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (translateFun a s c) p v) =
      linearPart s (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (translateFun a s c p) ↦
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (translateFun a s c p) (L v))
    (hasMFDerivAt_translateFun a s c p).mfderiv

/-- {lean}`translateFun a s c` preserves the inner product of tangent vectors. -/
private theorem inner_mfderiv_translateFun (a s c : ℝ) (p : SL2Tilde)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (translateFun a s c) p v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (translateFun a s c) p w) =
      inner ℝ v w := by
  rw [inner_def, inner_def, tangentSpaceCastModel_mfderiv_translateFun,
    tangentSpaceCastModel_mfderiv_translateFun]
  set v' := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v
  set w' := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w
  have h₁ : exp (-2 * (p.y + s)) * exp s * exp s = exp (-2 * p.y) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  have h₂ : exp (-(p.y + s)) * exp s = exp (-p.y) := by
    rw [← exp_add]
    ring_nf
  simp only [translateFun, y_mk, linearPart, xL, yL, zL, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
  linear_combination v'.1 * w'.1 * h₁ +
    (v'.2.2 * w'.1 + v'.1 * w'.2.2 + (exp (-(p.y + s)) * exp s + exp (-p.y)) * v'.1 * w'.1) * h₂

/-- The isometry $`(x, y, z) \mapsto (e^s x + a, y + s, z + c)` of
$`\widetilde{\operatorname{SL}_2\mathbb{R}}`: the lift of the hyperbolic isometry
$`w \mapsto e^s w + a` of the upper half-plane, followed by the translation by {lean}`c` along the
fibres. -/
def translate (a s c : ℝ) : Isom 𝓘(ℝ, ℝ × ℝ × ℝ) SL2Tilde where
  toFun := translateFun a s c
  invFun := translateFun (-(exp (-s) * a)) (-s) (-c)
  left_inv := translateFun_neg_translateFun a s c
  right_inv := translateFun_translateFun_neg a s c
  contMDiff_toFun := contMDiff_translateFun a s c
  contMDiff_invFun := contMDiff_translateFun _ _ _
  inner_mfderiv' := inner_mfderiv_translateFun a s c

@[simp]
theorem x_translate (a s c : ℝ) (p : SL2Tilde) : (translate a s c p).x = exp s * p.x + a :=
  (rfl)

@[simp]
theorem y_translate (a s c : ℝ) (p : SL2Tilde) : (translate a s c p).y = p.y + s := (rfl)

@[simp]
theorem z_translate (a s c : ℝ) (p : SL2Tilde) : (translate a s c p).z = p.z + c := (rfl)

/-- The isometry {lean}`translate 0 0 0` is the identity. -/
@[simp]
theorem translate_zero : translate 0 0 0 = 1 :=
  RiemannianIsometry.ext fun p ↦ by ext <;> simp [RiemannianIsometry.one_apply]

/-- The isometries {lean}`translate a s c` compose as the group
$`\operatorname{Aff}^+(\mathbb{R}) \times \mathbb{R}`: the affine maps $`w \mapsto e^s w + a`
compose by $`(a, s) \cdot (a', s') = (e^s(a') + a, s + s')`, and the fibre translations add. -/
@[simp]
theorem translate_mul_translate (a s c a' s' c' : ℝ) :
    translate a s c * translate a' s' c' = translate (exp s * a' + a) (s + s') (c + c') :=
  RiemannianIsometry.ext fun p ↦ by
    ext <;> simp [RiemannianIsometry.mul_apply, exp_add] <;> ring

/-- The inverse of {lean}`translate a s c` is $`\operatorname{translate}(-(e^{-s} a), -s, -c)`. -/
@[simp]
theorem translate_inv (a s c : ℝ) :
    (translate a s c)⁻¹ = translate (-(exp (-s) * a)) (-s) (-c) :=
  inv_eq_of_mul_eq_one_left <| by
    rw [translate_mul_translate, ← translate_zero]
    congr 1 <;> simp

/-- Distinct parameters give distinct isometries: {lean}`translate a s c` sends the point
$`(0, 0, 0)` to $`(a, s, c)`. -/
@[simp]
theorem translate_inj {a s c a' s' c' : ℝ} :
    translate a s c = translate a' s' c' ↔ a = a' ∧ s = s' ∧ c = c' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hs, hc⟩ ↦ ha ▸ hs ▸ hc ▸ rfl⟩
  have h₀ := DFunLike.congr_fun h (mk 0 0 0)
  exact ⟨by simpa using congrArg x h₀, by simpa using congrArg y h₀, by simpa using congrArg z h₀⟩

/-- The isometry $`\operatorname{translate}(q_x - e^{q_y - p_y} p_x, q_y - p_y, q_z - p_z)` sends
{lean}`p` to {lean}`q`. -/
theorem translate_apply_eq (p q : SL2Tilde) :
    translate (q.x - exp (q.y - p.y) * p.x) (q.y - p.y) (q.z - p.z) p = q := by
  ext <;> simp

/-- The isometry group of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` acts transitively:
$`\widetilde{\operatorname{SL}_2\mathbb{R}}` is a homogeneous Riemannian manifold. Already the
isometries {forward_lean}`translate a s c` act transitively. -/
instance isPretransitive_isom :
    MulAction.IsPretransitive (Isom 𝓘(ℝ, ℝ × ℝ × ℝ) SL2Tilde) SL2Tilde :=
  ⟨fun p q ↦ ⟨_, translate_apply_eq p q⟩⟩

/-! ### Self-maps in global coordinates

A self-map $`f` of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` reads in the global coordinates
$`\mathbb{R} \times \mathbb{R} \times \mathbb{R}` as its conjugate
{forward_lean}`toProd.conj f = toProd ∘ f ∘ toProd.symm` (Mathlib's {name}`Equiv.conj`). -/

/-- The extended chart of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` at every point is the global
coordinate equivalence. -/
private theorem extChartAt_eq (q : SL2Tilde) :
    extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q = toProd.toPartialEquiv :=
  -- `SL2Tilde` carries the charts of `ℝ × ℝ × ℝ`, and `toProd` is the identity.
  extChartAt_model_space_eq_id (𝕜 := ℝ) (toProd q)

/-- A self-map of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is its global-coordinate expression
read back through {name}`toProd`. -/
private theorem toProd_symm_comp_conj_comp (f : SL2Tilde → SL2Tilde) :
    toProd.symm ∘ toProd.conj f ∘ toProd = f := by
  funext p
  simp

/-- A self-map {lean}`f` of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is $`C^n` exactly when its
expression {lean}`toProd.conj f` in the global coordinates
$`\mathbb{R} \times \mathbb{R} \times \mathbb{R}` is $`C^n`. -/
theorem contMDiff_iff_contDiff_toProd_conj {n : ℕ∞ω} {f : SL2Tilde → SL2Tilde} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) n f ↔ ContDiff ℝ n (toProd.conj f) := by
  have hc : ⇑toProd ∘ f ∘ ⇑toProd.symm = toProd.conj f :=
    funext fun r ↦ (toProd.conj_apply f r).symm
  rw [contMDiff_iff]
  simp only [extChartAt_eq, Equiv.toPartialEquiv_apply, Equiv.toPartialEquiv_symm_apply,
    Equiv.toPartialEquiv_target, Equiv.toPartialEquiv_source, Set.preimage_univ, Set.inter_univ,
    contDiffOn_univ, hc]
  refine ⟨fun h ↦ h.2 (mk 0 0 0) (mk 0 0 0), fun h ↦ ⟨?_, fun _ _ ↦ h⟩⟩
  -- `f` is `toProd.conj f` read back through the coordinate homeomorphisms.
  simpa only [coe_toProdDiffeomorph, coe_toProdDiffeomorph_symm, toProd_symm_comp_conj_comp] using
    toProdDiffeomorph.symm.continuous.comp (h.continuous.comp toProdDiffeomorph.continuous)

/-- The derivative of the global-coordinate expression {lean}`toProd.conj f` of a self-map {lean}`f`
of $`\widetilde{\operatorname{SL}_2\mathbb{R}}` is the manifold derivative of {lean}`f`, read
through the canonical tangent-space identifications. No differentiability is assumed: both sides
vanish when {lean}`f` is not differentiable at {lean}`p`. -/
@[simp]
theorem fderiv_toProd_conj_apply (f : SL2Tilde → SL2Tilde) (p : SL2Tilde)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    fderiv ℝ (toProd.conj f) (toProd p) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u) =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (f p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f p u) := by
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) p f = toProd.conj f := by
    rw [writtenInExtChartAt, extChartAt_eq, extChartAt_eq]
    funext r
    simp
  by_cases hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f p
  · rw [hf.mfderiv, hw, extChartAt_eq]
    simp
  · have hd : ¬ DifferentiableAt ℝ (toProd.conj f) (toProd p) := fun hd ↦ hf <| by
      have h := (toProdDiffeomorph.symm.mdifferentiable (by simp) _).comp p
        (hd.mdifferentiableAt.comp p (toProdDiffeomorph.mdifferentiable (by simp) p))
      rwa [coe_toProdDiffeomorph_symm, toProd_symm_comp_conj_comp] at h
    rw [fderiv_zero_of_not_differentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hf]
    simp

end SL2Tilde

end TauCeti
