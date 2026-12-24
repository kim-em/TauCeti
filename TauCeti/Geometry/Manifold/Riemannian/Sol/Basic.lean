/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Analysis.Normed.Group.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# The model geometry Sol

{forward (full := TauCeti.Sol)}`Sol` is $`\mathbb{R}^3`, with coordinates $`(x, y, z)`, carrying the
Riemannian metric $`e^{2z} dx^2 + e^{-2z} dy^2 + dz^2`. It is one of Thurston's eight model
geometries of three-manifolds, the geometry of torus bundles over the circle with Anosov monodromy.

{forward (full := TauCeti.Sol)}`Sol` is also the solvable Lie group
$`\mathbb{R}^2 \rtimes \mathbb{R}` in which $`\mathbb{R}` acts on $`\mathbb{R}^2` by
$`t \cdot (x, y) = (e^{-t} x, e^t y)`: the product is
$`(a, b, c) * (x, y, z) = (e^{-c} x + a, e^{c} y + b, c + z)`. The metric is left-invariant, so left
multiplication by any element is a Riemannian isometry. This gives an injective group homomorphism
from {forward (full := TauCeti.Sol)}`Sol` into its isometry group, and already its image acts
transitively, so {forward (full := TauCeti.Sol)}`Sol` is a homogeneous Riemannian manifold.

## Main definitions

* {forward}`TauCeti.Sol`: the model geometry Sol, with the coordinate equivalence
  {forward (full := TauCeti.Sol.toProd)}`Sol.toProd` to $`\mathbb{R}^3`, its smooth version
  {forward (full := TauCeti.Sol.toProdDiffeomorph)}`Sol.toProdDiffeomorph`, and the coordinates
  {forward (full := TauCeti.Sol.x)}`Sol.x`, {forward (full := TauCeti.Sol.y)}`Sol.y`,
  {forward (full := TauCeti.Sol.z)}`Sol.z`.
* {forward}`TauCeti.Sol.instGroup`: the group structure of {forward (full := TauCeti.Sol)}`Sol`;
  multiplication and inversion are analytic, so {forward (full := TauCeti.Sol)}`Sol` is a
  real-analytic Lie group
  ({forward_lean (ns := TauCeti)}`LieGroup (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ)) (⊤ : WithTop ℕ∞) Sol`)
  and a topological group.
* {forward}`TauCeti.Sol.riemannianMetric`: the analytic metric $`e^{2z} dx^2 + e^{-2z} dy^2 + dz^2`,
  which is the {name (full := Bundle.RiemannianBundle)}`RiemannianBundle` instance of
  {forward (full := TauCeti.Sol)}`Sol`.
* {forward}`TauCeti.Sol.toIsom`: left multiplication, as a homomorphism from
  {forward (full := TauCeti.Sol)}`Sol` to its isometry group.

## Main results

* {forward}`TauCeti.Sol.inner_def`: the inner product of two tangent vectors at a point of height
  {forward (full := TauCeti.Sol.z)}`z` is $`e^{2z} v_1 w_1 + e^{-2z} v_2 w_2 + v_3 w_3`.
* {forward}`TauCeti.Sol.toIsom_injective`: distinct elements of {forward (full := TauCeti.Sol)}`Sol`
  give distinct isometries.
* {forward}`TauCeti.Sol.isPretransitive_isom`: the isometry group of
  {forward (full := TauCeti.Sol)}`Sol` acts transitively on it.

## References

* W. P. Thurston, _Three-Dimensional Geometry and Topology, Vol. 1_, Princeton (1997), §3.8
  (the eight model geometries).
* P. Scott, _The geometries of 3-manifolds_, Bull. London Math. Soc. 15 (1983) 401–487,
  Section 4, pp. 470–472 (the geometry Sol and its metric).
-/

public section

open Bundle Manifold Real
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-- Thurston's model geometry Sol: the space $`\mathbb{R}^3`, with coordinates $`(x, y, z)`,
carrying the left-invariant Riemannian metric $`e^{2z} dx^2 + e^{-2z} dy^2 + dz^2` of the solvable
Lie group $`\mathbb{R}^2 \rtimes \mathbb{R}`. -/
def Sol : Type := ℝ × ℝ × ℝ

namespace Sol

/-- The coordinates $`(x, y, z)` of a point of {name}`Sol`, as an equivalence with $`\mathbb{R}^3`.
-/
def toProd : Sol ≃ ℝ × ℝ × ℝ := Equiv.refl _

/- `Sol` is a type synonym for `ℝ × ℝ × ℝ`, so that it can carry its own group structure and
`RiemannianBundle` instance. Its topology and charts are those of `ℝ × ℝ × ℝ`. -/

instance : TopologicalSpace Sol := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))

instance : T2Space Sol := inferInstanceAs (T2Space (ℝ × ℝ × ℝ))

/-- Sol is contractible: its underlying topology is that of real three-space. -/
instance : ContractibleSpace Sol := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ))

instance : ChartedSpace (ℝ × ℝ × ℝ) Sol := inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ω Sol :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ))

instance : LocallyCompactSpace Sol := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ × ℝ))

instance : SecondCountableTopology Sol := inferInstanceAs (SecondCountableTopology (ℝ × ℝ × ℝ))

/-- The point of {name}`Sol` with coordinates $`(x, y, z)`. -/
def mk (x y z : ℝ) : Sol := toProd.symm (x, y, z)

/-- The first coordinate of a point of {name}`Sol`. -/
def x (p : Sol) : ℝ := (toProd p).1

/-- The second coordinate of a point of {name}`Sol`. -/
def y (p : Sol) : ℝ := (toProd p).2.1

/-- The third coordinate, or height, of a point of {name}`Sol`. -/
def z (p : Sol) : ℝ := (toProd p).2.2

@[simp] theorem x_mk (a b c : ℝ) : (mk a b c).x = a := (rfl)

@[simp] theorem y_mk (a b c : ℝ) : (mk a b c).y = b := (rfl)

@[simp] theorem z_mk (a b c : ℝ) : (mk a b c).z = c := (rfl)

@[simp] theorem toProd_mk (a b c : ℝ) : toProd (mk a b c) = (a, b, c) := (rfl)

@[simp] theorem x_toProd_symm (r : ℝ × ℝ × ℝ) : (toProd.symm r).x = r.1 := (rfl)

@[simp] theorem y_toProd_symm (r : ℝ × ℝ × ℝ) : (toProd.symm r).y = r.2.1 := (rfl)

@[simp] theorem z_toProd_symm (r : ℝ × ℝ × ℝ) : (toProd.symm r).z = r.2.2 := (rfl)

@[simp] theorem fst_toProd (p : Sol) : (toProd p).1 = p.x := (rfl)

@[simp] theorem fst_snd_toProd (p : Sol) : (toProd p).2.1 = p.y := (rfl)

@[simp] theorem snd_snd_toProd (p : Sol) : (toProd p).2.2 = p.z := (rfl)

/-- A point of {name}`Sol` is determined by its coordinates. -/
@[ext]
theorem ext {p q : Sol} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q :=
  toProd.injective (Prod.ext hx (Prod.ext hy hz))

@[simp]
theorem mk_x_y_z (p : Sol) : mk p.x p.y p.z = p := (rfl)

/- `Sol` carries the charts of `ℝ × ℝ × ℝ` and `toProd` is the identity map of the type synonym,
so the global coordinates and their inverse are smooth to every order, analyticity included. -/

/-- The global coordinates of {name}`Sol` are $`C^n` for every {lean}`n`, analyticity included. -/
theorem contMDiff_toProd {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) n toProd :=
  contMDiff_id

/-- The inverse of the global coordinates of {name}`Sol` is $`C^n` for every {lean}`n`, analyticity
included. -/
theorem contMDiff_toProd_symm {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) n toProd.symm :=
  contMDiff_id

/-- The global coordinate diffeomorphism of Sol with real three-space. -/
def toProdDiffeomorph : Sol ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯
    (ℝ × ℝ × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_toProd
  contMDiff_invFun := contMDiff_toProd_symm

@[simp] theorem coe_toProdDiffeomorph : ⇑toProdDiffeomorph = toProd := (rfl)

@[simp] theorem coe_toProdDiffeomorph_symm : ⇑toProdDiffeomorph.symm = toProd.symm := (rfl)

/-- The differential of the global coordinates reads a tangent vector in the model of Sol. -/
@[simp] theorem mfderiv_toProd_apply (p : Sol) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd p v =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v :=
  congrArg (fun L => L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

/-- The differential of the inverse global coordinates retains the model vector. -/
@[simp] theorem tangentSpaceCastModel_mfderiv_toProd_symm (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd.symm p v) = v :=
  congrArg (fun L => L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

/-- A map linear in Sol's global coordinates has that linear map as its differential,
read in the canonical model-space tangent identifications. -/
theorem tangentSpaceCastModel_mfderiv_of_eq_linear (Ψ : Sol → Sol)
    (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (hΨ : ∀ p : Sol, Ψ p = toProd.symm (L (toProd p))) (p : Sol)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (Ψ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Ψ p u) =
      L (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u) := by
  have heq : (Ψ : Sol → Sol) = toProd.symm ∘ L ∘ toProd := funext hΨ
  have hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd := by
    simpa only [coe_toProdDiffeomorph] using
      toProdDiffeomorph.mdifferentiable (by simp)
  have hg : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd.symm := by
    simpa only [coe_toProdDiffeomorph_symm] using
      toProdDiffeomorph.symm.mdifferentiable (by simp)
  rw [heq, mfderiv_comp_apply p (hg _) (L.differentiable.mdifferentiable.comp hf p)]
  simp only [Function.comp_apply]
  rw [tangentSpaceCastModel_mfderiv_toProd_symm,
    mfderiv_comp_apply p L.differentiableAt.mdifferentiableAt (hf p),
    L.mfderiv_eq, mfderiv_toProd_apply]
  rfl

/-! ### The group structure -/

/-- The product $`(a, b, c) * (x, y, z) = (e^{-c} x + a, e^{c} y + b, c + z)` of the semidirect
product $`\mathbb{R}^2 \rtimes \mathbb{R}`. -/
instance : Mul Sol := ⟨fun p q ↦ mk (exp (-p.z) * q.x + p.x) (exp p.z * q.y + p.y) (p.z + q.z)⟩

instance : One Sol := ⟨mk 0 0 0⟩

instance : Inv Sol := ⟨fun p ↦ mk (-(exp p.z * p.x)) (-(exp (-p.z) * p.y)) (-p.z)⟩

@[simp] theorem x_mul (p q : Sol) : (p * q).x = exp (-p.z) * q.x + p.x := (rfl)

@[simp] theorem y_mul (p q : Sol) : (p * q).y = exp p.z * q.y + p.y := (rfl)

@[simp] theorem z_mul (p q : Sol) : (p * q).z = p.z + q.z := (rfl)

@[simp] theorem x_one : (1 : Sol).x = 0 := (rfl)

@[simp] theorem y_one : (1 : Sol).y = 0 := (rfl)

@[simp] theorem z_one : (1 : Sol).z = 0 := (rfl)

@[simp] theorem x_inv (p : Sol) : p⁻¹.x = -(exp p.z * p.x) := (rfl)

@[simp] theorem y_inv (p : Sol) : p⁻¹.y = -(exp (-p.z) * p.y) := (rfl)

@[simp] theorem z_inv (p : Sol) : p⁻¹.z = -p.z := (rfl)

/-- {name}`Sol` is a group: the semidirect product $`\mathbb{R}^2 \rtimes \mathbb{R}` in which
$`t \in \mathbb{R}` acts on $`\mathbb{R}^2` by $`(x, y) \mapsto (e^{-t} x, e^t y)`. -/
instance instGroup : Group Sol where
  mul_assoc p q r := by
    ext <;> simp [exp_add] <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext <;> simp

/-! ### The Lie group structure -/

/-- {name}`Sol` is a real-analytic Lie group: in the global coordinates, multiplication and
inversion are given by analytic formulas. -/
instance : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ω Sol where
  contMDiff_mul := by
    have hmul : (fun p : Sol × Sol ↦ p.1 * p.2) =
        toProd.symm ∘ (fun r : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ ↦
          (exp (-r.1.2.2) * r.2.1 + r.1.1, exp r.1.2.2 * r.2.2.1 + r.1.2.1, r.1.2.2 + r.2.2.2)) ∘
          Prod.map toProd toProd := by
      funext p
      ext <;> simp
    rw [hmul]
    refine contMDiff_toProd_symm.comp (.comp ?_ (contMDiff_toProd.prodMap contMDiff_toProd))
    -- The model of `ℝ³ × ℝ³` is the product of the models of the two factors.
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ContDiff.contMDiff (by fun_prop)
  contMDiff_inv := by
    have hinv : (fun p : Sol ↦ p⁻¹) =
        toProd.symm ∘ (fun r : ℝ × ℝ × ℝ ↦ (-(exp r.2.2 * r.1), -(exp (-r.2.2) * r.2.1), -r.2.2)) ∘
          toProd := by
      funext p
      ext <;> simp
    rw [hinv]
    exact contMDiff_toProd_symm.comp ((ContDiff.contMDiff (by fun_prop)).comp contMDiff_toProd)

instance : IsTopologicalGroup Sol := topologicalGroup_of_lieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ω

/-! ### The metric -/

/-- The coordinate functional {name}`x`. -/
private def xL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- The coordinate functional {name}`y`. -/
private def yL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The coordinate functional {name}`z`. -/
private def zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The bilinear form $`e^{2t} dx^2 + e^{-2t} dy^2 + dz^2` on $`\mathbb{R}^3`. -/
private def form (t : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (exp (2 * t) • xL).smulRight xL + (exp (-2 * t) • yL).smulRight yL + zL.smulRight zL

private theorem form_apply (t : ℝ) (v w : ℝ × ℝ × ℝ) :
    form t v w = exp (2 * t) * v.1 * w.1 + exp (-2 * t) * v.2.1 * w.2.1 + v.2.2 * w.2.2 := by
  simp [form, xL, yL, zL]

private theorem contDiff_form : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ ↦ form r.2.2 := by
  have hz : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ ↦ r.2.2 := zL.contDiff
  unfold form
  exact ((((contDiff_const.mul hz).exp.smul_const _).smulRight contDiff_const).add
    (((contDiff_const.mul hz).exp.smul_const _).smulRight contDiff_const)).add contDiff_const

private theorem isCoercive_form (t : ℝ) : IsCoercive (form t) := by
  refine ⟨exp (-2 * |t|), exp_pos _, fun v ↦ ?_⟩
  have h₁ : exp (-2 * |t|) ≤ exp (2 * t) := exp_le_exp.2 (by linarith [neg_abs_le t])
  have h₂ : exp (-2 * |t|) ≤ exp (-2 * t) := exp_le_exp.2 (by linarith [le_abs_self t])
  have h₃ : exp (-2 * |t|) ≤ 1 := exp_le_one_iff.2 (by linarith [abs_nonneg t])
  have hv : ‖v‖ * ‖v‖ ≤ v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 := by
    simpa only [sq] using v.norm_mul_self_le_sq_add_sq_add_sq
  rw [form_apply, mul_assoc]
  calc exp (-2 * |t|) * (‖v‖ * ‖v‖)
      ≤ exp (-2 * |t|) * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) :=
        mul_le_mul_of_nonneg_left hv (exp_pos _).le
    _ ≤ exp (2 * t) * v.1 * v.1 + exp (-2 * t) * v.2.1 * v.2.1 + v.2.2 * v.2.2 := by
        nlinarith [mul_le_mul_of_nonneg_right h₁ (mul_self_nonneg v.1),
          mul_le_mul_of_nonneg_right h₂ (mul_self_nonneg v.2.1),
          mul_le_mul_of_nonneg_right h₃ (mul_self_nonneg v.2.2)]

/-- The analytic Riemannian metric $`e^{2z} dx^2 + e^{-2z} dy^2 + dz^2` of {name}`Sol`: the metric
{name}`coerciveRiemannianMetric` of $`\mathbb{R} \times \mathbb{R} \times \mathbb{R}` for this field
of bilinear forms, read on the type synonym {name}`Sol`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ)
      (fun p : Sol ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  coerciveRiemannianMetric (fun r : ℝ × ℝ × ℝ ↦ form r.2.2) contDiff_form
    (fun r v w ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form r.2.2

/-- The metric of {name}`Sol` at {lean}`p` is $`e^{2z} v_1 w_1 + e^{-2z} v_2 w_2 + v_3 w_3`, where
{name}`z` is the height of {lean}`p` and the tangent vectors are read in the model space
$`\mathbb{R}^3`. -/
@[simp]
theorem riemannianMetric_inner (p : Sol) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    riemannianMetric.inner p v w =
      exp (2 * p.z) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1 +
        exp (-2 * p.z) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.1 +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.2 :=
  (coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v w).trans (form_apply _ _ _)

/-- {name}`Sol` carries the metric $`e^{2z} dx^2 + e^{-2z} dy^2 + dz^2`. -/
instance : RiemannianBundle (fun p : Sol ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- The metric of {name}`Sol` is analytic. -/
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ)
    (fun p : Sol ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- The metric of {name}`Sol` is continuous, as the Riemannian volume construction requires. -/
instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ)
    (fun p : Sol ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The inner product of two tangent vectors {lean}`v`, {lean}`w` at a point {lean}`p` of
{name}`Sol` is $`e^{2z} v_1 w_1 + e^{-2z} v_2 w_2 + v_3 w_3`, where {name}`z` is the height of
{lean}`p`. -/
@[simp]
theorem inner_def (p : Sol) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    inner ℝ v w =
      exp (2 * p.z) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1 +
        exp (-2 * p.z) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.1 +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.2 :=
  riemannianMetric_inner p v w

section Coordinates

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)

/-- A Sol isometry is smooth when expressed in global coordinates. -/
theorem contDiff_toProd_isometry (Φ : Isom J Sol) :
    ContDiff ℝ ∞ ((toProd ∘ Φ) ∘ toProd.symm) := by
  simpa only [Diffeomorph.coe_trans, coe_toProdDiffeomorph,
    coe_toProdDiffeomorph_symm, RiemannianIsometry.coe_toDiffeomorph] using
    (toProdDiffeomorph.symm.trans (Φ.toDiffeomorph.trans toProdDiffeomorph)).contMDiff.contDiff

/-- The ordinary derivative of a Sol isometry in global coordinates is its manifold
derivative, read through the canonical tangent-space identifications. -/
@[simp]
theorem fderiv_toProd_isometry_apply (Φ : Isom J Sol) (p : Sol)
    (u : TangentSpace J p) :
    fderiv ℝ ((toProd ∘ Φ) ∘ toProd.symm) (toProd p) (tangentSpaceCastModel J p u) =
      tangentSpaceCastModel J (Φ p) (mfderiv J J Φ p u) := by
  let f : P → P := (toProd ∘ Φ) ∘ toProd.symm
  have hfc : ContDiff ℝ ∞ f := contDiff_toProd_isometry Φ
  have hf : MDifferentiable J J toProd := by
    simpa only [coe_toProdDiffeomorph] using toProdDiffeomorph.mdifferentiable (by simp)
  have hg : MDifferentiable J J toProd.symm := by
    simpa only [coe_toProdDiffeomorph_symm] using toProdDiffeomorph.symm.mdifferentiable (by simp)
  have hm := (hfc.differentiable (by simp) (toProd p)).hasFDerivAt.hasMFDerivAt.mfderiv
  simp only [f] at hm
  rw [← hm]
  -- The derivative between coordinate spaces has canonical tangent identifications.
  -- Insert them before rewriting, so no rewrite relies on their underlying types.
  change tangentSpaceCastModel J (f (toProd p))
    (mfderiv J J f (toProd p)
      ((tangentSpaceCastModel J (toProd p)).symm (tangentSpaceCastModel J p u))) = _
  dsimp only [f]
  -- Apply the chain rule to tangent vectors before simplifying the intermediate
  -- base points; this keeps the dependent tangent-space types aligned.
  rw [mfderiv_comp_apply (toProd p) (hf.comp Φ.mdifferentiable _) (hg _),
    mfderiv_comp_apply (toProd.symm (toProd p)) (hf _) (Φ.mdifferentiableAt _)]
  rw [mfderiv_toProd_apply]
  -- The outer coordinate-space cast is the identity on its model vector.
  change tangentSpaceCastModel J (Φ p)
    (mfderiv J J Φ p
      (mfderiv J J toProd.symm (toProd p)
        ((tangentSpaceCastModel J (toProd p)).symm (tangentSpaceCastModel J p u)))) = _
  have hu : mfderiv J J toProd.symm (toProd p)
      ((tangentSpaceCastModel J (toProd p)).symm (tangentSpaceCastModel J p u)) = u :=
    by
      have h := toProdDiffeomorph.mfderiv_symm_apply_mfderiv_apply (by simp) p u
      rw [coe_toProdDiffeomorph_symm, coe_toProdDiffeomorph, mfderiv_toProd_apply] at h
      exact h
  exact congrArg (fun v => tangentSpaceCastModel J (Φ p) (mfderiv J J Φ p v)) hu

end Coordinates

/-! ### Left multiplication is an isometry -/

/-- The linear part $`(v_1, v_2, v_3) \mapsto (e^{-c} v_1, e^c v_2, v_3)` of left multiplication by
a point {lean}`p` of height $`c`. -/
private def linearPart (p : Sol) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (exp (-p.z) • xL).prod ((exp p.z • yL).prod zL)

/-- In coordinates, left multiplication by {lean}`p` is the affine map with linear part
{lean}`linearPart p` and translation part {lean}`p`. -/
private theorem mul_left_eq (p : Sol) :
    (p * ·) = toProd.symm ∘ (fun r ↦ linearPart p r + toProd p) ∘ toProd := by
  funext q
  ext <;> simp [linearPart, xL, yL, zL, add_comm]

/- `Sol` has the charts of `ℝ × ℝ × ℝ` and `toProd` is the identity, so the result below is the
corresponding statement about the affine map `r ↦ linearPart p r + toProd p` of `ℝ × ℝ × ℝ`. -/

private theorem hasMFDerivAt_mul_left (p q : Sol) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q (linearPart p) := by
  rw [mul_left_eq]
  exact ((linearPart p).hasFDerivAt.add_const (toProd p)).hasMFDerivAt

/-- The differential of left multiplication by {lean}`p`, read in the model space, is
{lean}`linearPart p`. -/
private theorem tangentSpaceCastModel_mfderiv_mul_left (p q : Sol)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (p * q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q v) =
      linearPart p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q v) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (p * q) ↦
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (p * q) (L v)) (hasMFDerivAt_mul_left p q).mfderiv

/-- Left multiplication by {lean}`p` preserves the inner product of tangent vectors. -/
private theorem inner_mfderiv_mul_left (p q : Sol) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q w) =
      inner ℝ v w := by
  rw [inner_def, inner_def, tangentSpaceCastModel_mfderiv_mul_left,
    tangentSpaceCastModel_mfderiv_mul_left]
  have h₁ : exp (2 * (p * q).z) * exp (-p.z) * exp (-p.z) = exp (2 * q.z) := by
    rw [← exp_add, ← exp_add, z_mul]
    ring_nf
  have h₂ : exp (-2 * (p * q).z) * exp p.z * exp p.z = exp (-2 * q.z) := by
    rw [← exp_add, ← exp_add, z_mul]
    ring_nf
  simp only [linearPart, xL, yL, zL, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
  linear_combination
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q v).1 *
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q w).1 * h₁ +
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q v).2.1 *
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q w).2.1 * h₂

/-- Left multiplication by {lean}`p`, as an isometry of {name}`Sol`. -/
private def mulLeft (p : Sol) : Isom 𝓘(ℝ, ℝ × ℝ × ℝ) Sol where
  toFun := (p * ·)
  invFun := (p⁻¹ * ·)
  left_inv q := inv_mul_cancel_left p q
  right_inv q := mul_inv_cancel_left p q
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left
  inner_mfderiv' q v w := by
    -- The underlying map of the diffeomorphism under construction is `(p * ·)` by definition;
    -- `change` states the goal in terms of that function, so that its differential applies.
    change inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q w) = inner ℝ v w
    exact inner_mfderiv_mul_left p q v w

private theorem mulLeft_apply (p q : Sol) : mulLeft p q = p * q := (rfl)

/-- Left multiplication, as a group homomorphism from {name}`Sol` to its isometry group: the metric
of {name}`Sol` is left-invariant. -/
def toIsom : Sol →* Isom 𝓘(ℝ, ℝ × ℝ × ℝ) Sol where
  toFun := mulLeft
  map_one' := RiemannianIsometry.ext fun q ↦ by
    rw [mulLeft_apply, RiemannianIsometry.one_apply, one_mul]
  map_mul' p p' := RiemannianIsometry.ext fun q ↦ by
    rw [RiemannianIsometry.mul_apply, mulLeft_apply, mulLeft_apply, mulLeft_apply, mul_assoc]

/-- The isometry {lean}`toIsom p` is left multiplication by {lean}`p`. -/
@[simp]
theorem toIsom_apply (p q : Sol) : toIsom p q = p * q := (rfl)

/-- Distinct elements of {name}`Sol` act by distinct isometries. -/
theorem toIsom_injective : Function.Injective toIsom := fun p p' h ↦ by
  simpa using DFunLike.congr_fun h 1

/-- The isometry group of {name}`Sol` acts transitively: {name}`Sol` is a homogeneous Riemannian
manifold. This is transferred along {name}`toIsom` from the transitive action of {name}`Sol` on
itself by left multiplication. -/
instance isPretransitive_isom : MulAction.IsPretransitive (Isom 𝓘(ℝ, ℝ × ℝ × ℝ) Sol) Sol :=
  .of_smul_eq toIsom fun {_ _} ↦ by rw [RiemannianIsometry.smul_def, toIsom_apply, smul_eq_mul]

end Sol

end TauCeti
