/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler vector field of a vector bundle

The fibres of a vector bundle $`V \to B` are vector spaces, so every vector $`z` in the total space
lies on the line $`t \mapsto t \cdot z` through the origin of its fibre. The velocity of that line
at $`t = 1` is the *Euler vector field* (or radial vector field) of the bundle
({forward}`TauCeti.vectorBundleEulerField`). In a bundle chart with coordinates $`(x, \xi)` it is
$`\xi \, \partial_\xi`: at $`z` its coordinates are $`(0, \xi)`, where $`\xi` is the fibre
coordinate of $`z` ({forward}`TauCeti.vectorBundleEulerField_eq_trivializationAt`). It is vertical,
that is, killed by the derivative of the projection
({forward}`TauCeti.mfderiv_proj_vectorBundleEulerField`), it vanishes along the zero section
({forward}`TauCeti.vectorBundleEulerField_zero`), and it is smooth
({forward}`TauCeti.contMDiff_vectorBundleEulerField`). The differential of a map sends it to the
velocity of the image of the line $`t \mapsto t \cdot z`
({forward}`TauCeti.mfderiv_vectorBundleEulerField`), so maps between vector bundles which are linear
on fibres preserve Euler vector fields
({forward}`TauCeti.mfderiv_vectorBundleEulerField_of_linear`).

It is the infinitesimal generator of the fibre dilations $`z \mapsto c \cdot z`
({name}`TauCeti.vectorBundleScalarDiffeomorph`): on a real vector bundle, the curve
$`t \mapsto e^t \cdot z` is an integral curve of the Euler vector field
({forward}`TauCeti.isMIntegralCurve_vectorBundleEulerField`). These curves are defined for all time,
so the Euler vector field is complete
({forward}`TauCeti.isCompleteVectorField_vectorBundleEulerField`). On a cotangent bundle it is the
field $`p \, \partial_p`, the Liouville vector field of the canonical symplectic structure.

## Main declarations

* {forward}`TauCeti.vectorBundleEulerField`: the Euler vector field.
* {forward}`TauCeti.hasMFDerivAt_vectorBundleEulerField`: it is the velocity at $`t = 1` of
  $`t \mapsto t \cdot z`.
* {forward}`TauCeti.mfderiv_vectorBundleEulerField`: its image under a differential is the velocity
  of the image of the line $`t \mapsto t \cdot z`.
* {forward}`TauCeti.mfderiv_vectorBundleEulerField_of_linear`: fibrewise linear maps preserve it.
* {forward}`TauCeti.vectorBundleEulerField_eq_trivializationAt`: its coordinates in the chart at
  $`z`.
* {forward}`TauCeti.mfderiv_proj_vectorBundleEulerField`: it is vertical.
* {forward}`TauCeti.contMDiff_vectorBundleEulerField`: it is a smooth section of the tangent bundle
  of the total space.
* {forward}`TauCeti.isMIntegralCurve_vectorBundleEulerField`: on a real vector bundle, the curves
  $`t \mapsto e^t \cdot z` are integral curves of it.
* {forward}`TauCeti.isCompleteVectorField_vectorBundleEulerField`: it is complete.

## References

* S. Lang, _Fundamentals of Differential Geometry_, Graduate Texts in Mathematics 191, Springer,
  1999, Chapter IV (sprays, and the dilations of the fibres of a vector bundle).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable (I) in
/-- The *Euler vector field* of a vector bundle: at a vector {lean}`z` of the total space, the
velocity at $`t = 1` of the line $`t \mapsto t \cdot z` in the fibre of {lean}`z`. In a bundle chart
with coordinates $`(x, \xi)` it is $`\xi \, \partial_\xi`
({forward}`TauCeti.vectorBundleEulerField_eq_trivializationAt`). -/
def vectorBundleEulerField (z : TotalSpace F V) : TangentSpace (I.prod 𝓘(𝕜, F)) z :=
  mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun t : 𝕜 ↦ (⟨z.proj, t • z.snd⟩ : TotalSpace F V)) 1 (1 : 𝕜)

/-- The line $`t \mapsto t \cdot z` has velocity $`(0, \xi)` at $`t = 1`, read in the chart at
{lean}`z`, where $`\xi` is the fibre coordinate of {lean}`z`. -/
private theorem hasMFDerivAt_smul_aux (z : TotalSpace F V) :
    HasMFDerivAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun t : 𝕜 ↦ (⟨z.proj, t • z.snd⟩ : TotalSpace F V)) 1
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight ((0 : E), (trivializationAt F V z.proj z).2)) := by
  simpa only [one_smul] using
    z.hasMFDerivAt_smul_curve (IB := I) (hasDerivAt_id' (1 : 𝕜))

/-- *Chart formula for the Euler vector field.* Read in the chart at {lean}`z`, where tangent
vectors at {lean}`z` are their own coordinates, the Euler vector field at {lean}`z` is $`(0, \xi)`,
with $`\xi` the fibre coordinate of {lean}`z` in the trivialization at its base point. -/
theorem vectorBundleEulerField_eq_trivializationAt (z : TotalSpace F V) :
    vectorBundleEulerField I z = ((0 : E), (trivializationAt F V z.proj z).2) := by
  rw [vectorBundleEulerField, (hasMFDerivAt_smul_aux z).mfderiv]
  -- `smulRight 1 v` sends `1` to `1 • v`.
  exact one_smul 𝕜 _

/-- The Euler vector field at {lean}`z` is the velocity at $`t = 1` of the line
$`t \mapsto t \cdot z`. -/
theorem hasMFDerivAt_vectorBundleEulerField (z : TotalSpace F V) :
    HasMFDerivAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun t : 𝕜 ↦ (⟨z.proj, t • z.snd⟩ : TotalSpace F V)) 1
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (vectorBundleEulerField I z)) := by
  rw [vectorBundleEulerField_eq_trivializationAt]
  exact hasMFDerivAt_smul_aux z

/-- *The Euler vector field along a map.* The differential at {lean}`z` of a map {lean}`f` sends the
Euler vector field to the velocity at $`t = 1` of the image under {lean}`f` of the line
$`t \mapsto t \cdot z`. -/
theorem mfderiv_vectorBundleEulerField {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : TotalSpace F V → M'} {z : TotalSpace F V}
    (hf : MDifferentiableAt (I.prod 𝓘(𝕜, F)) I' f z) :
    mfderiv (I.prod 𝓘(𝕜, F)) I' f z (vectorBundleEulerField I z) =
      mfderiv 𝓘(𝕜) I' (f ∘ fun t : 𝕜 ↦ (⟨z.proj, t • z.snd⟩ : TotalSpace F V)) 1 (1 : 𝕜) :=
  (mfderiv_comp_apply_of_eq (1 : 𝕜) hf (hasMFDerivAt_vectorBundleEulerField z).mdifferentiableAt
    (by simp) (1 : 𝕜)).symm

/-- *Fibrewise linear maps preserve Euler vector fields.* A map between the total spaces of two
vector bundles which covers a map {lean}`g` of the bases and is linear on each fibre sends the Euler
vector field to the Euler vector field, at every point where it is differentiable. -/
theorem mfderiv_vectorBundleEulerField_of_linear {E' H' B' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace B']
    [ChartedSpace H' B'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {V' : B' → Type*}
    [∀ b, AddCommMonoid (V' b)] [∀ b, Module 𝕜 (V' b)] [∀ b, TopologicalSpace (V' b)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V']
    {f : TotalSpace F V → TotalSpace F' V'} {g : B → B'} (φ : ∀ b, V b →ₗ[𝕜] V' (g b))
    (hfφ : ∀ w, f w = ⟨g w.proj, φ w.proj w.snd⟩) {z : TotalSpace F V}
    (hf : MDifferentiableAt (I.prod 𝓘(𝕜, F)) (I'.prod 𝓘(𝕜, F')) f z) :
    mfderiv (I.prod 𝓘(𝕜, F)) (I'.prod 𝓘(𝕜, F')) f z (vectorBundleEulerField I z) =
      vectorBundleEulerField I' (f z) := by
  -- The image of the line `t ↦ t • z` is the line `t ↦ t • f z`.
  have hline : (f ∘ fun t : 𝕜 ↦ (⟨z.proj, t • z.snd⟩ : TotalSpace F V)) =
      fun t ↦ (⟨(f z).proj, t • (f z).snd⟩ : TotalSpace F' V') := by
    funext t
    rw [Function.comp_apply, hfφ, hfφ z, map_smul]
  rw [mfderiv_vectorBundleEulerField hf, hline, vectorBundleEulerField]

omit [VectorBundle 𝕜 F V] in
/-- The Euler vector field vanishes along the zero section. -/
@[simp]
theorem vectorBundleEulerField_zero (b : B) :
    vectorBundleEulerField I (⟨b, 0⟩ : TotalSpace F V) = 0 := by
  -- The line `t ↦ t • 0` is the constant curve at the zero of the fibre.
  have hline : (fun t : 𝕜 ↦ (⟨(⟨b, 0⟩ : TotalSpace F V).proj, t • (⟨b, 0⟩ : TotalSpace F V).snd⟩ :
      TotalSpace F V)) = fun _ ↦ ⟨b, 0⟩ :=
    funext fun t ↦ by simp
  rw [vectorBundleEulerField, hline, mfderiv_const]
  -- The goal `(0 : TangentSpace _ 1 →L[𝕜] TangentSpace _ _) 1 = 0` holds by definition:
  -- `TangentSpace` is a type synonym, so the generic `zero_apply` instance does not fire.
  rfl

/-- The Euler vector field is *vertical*: the derivative of the bundle projection kills it. -/
@[simp]
theorem mfderiv_proj_vectorBundleEulerField (z : TotalSpace F V) :
    mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) z (vectorBundleEulerField I z) = 0 := by
  -- The projection of the line `t ↦ t • z` is the constant curve at the base point of `z`.
  have h := mfderiv_comp_apply_of_eq (1 : 𝕜) (y := z)
    ((contMDiff_proj V).mdifferentiableAt (n := 1) one_ne_zero)
    (hasMFDerivAt_vectorBundleEulerField (I := I) z).mdifferentiableAt (by simp) (1 : 𝕜)
  rw [show (π F V ∘ fun t : 𝕜 ↦ (⟨z.proj, t • z.snd⟩ : TotalSpace F V)) = fun _ ↦ z.proj from rfl,
    mfderiv_const] at h
  exact h.symm

/-- *Smoothness of the Euler vector field.* The Euler vector field is a $`C^m` section of the
tangent bundle of the total space, for every {lean}`m`. -/
theorem contMDiff_vectorBundleEulerField {m : ℕ∞ω}
    [IsManifold (I.prod 𝓘(𝕜, F)) 1 (TotalSpace F V)] :
    ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)).tangent m
      (fun z ↦ (⟨z, vectorBundleEulerField I z⟩ :
        TangentBundle (I.prod 𝓘(𝕜, F)) (TotalSpace F V))) := by
  -- The fibre dilation `(t, z) ↦ t • z` as a single map on `𝕜 × V`.
  let Φ : 𝕜 × TotalSpace F V → TotalSpace F V := fun p ↦ ⟨p.2.proj, p.1 • p.2.snd⟩
  have hΦ : ContMDiff (𝓘(𝕜).prod (I.prod 𝓘(𝕜, F))) (I.prod 𝓘(𝕜, F)) ω Φ :=
    contMDiff_fst.smul_totalSpace contMDiff_snd
  -- The unit vector along the scalar factor, at the point `(1, z)`.
  let σ : TotalSpace F V → TangentBundle (𝓘(𝕜).prod (I.prod 𝓘(𝕜, F))) (𝕜 × TotalSpace F V) :=
    fun z ↦ (equivTangentBundleProd 𝓘(𝕜) 𝕜 (I.prod 𝓘(𝕜, F)) (TotalSpace F V)).symm
      (⟨1, (1 : 𝕜)⟩, ⟨z, 0⟩)
  have hσ : ContMDiff (I.prod 𝓘(𝕜, F)) (𝓘(𝕜).prod (I.prod 𝓘(𝕜, F))).tangent m σ :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (contMDiff_zeroSection 𝕜 (TangentSpace (I.prod 𝓘(𝕜, F)))))
  refine ((hΦ.contMDiff_tangentMap le_top).comp hσ).congr fun z ↦ ?_
  simp only [Function.comp_apply, σ, tangentMap, equivTangentBundleProd_symm_apply_snd]
  rw [equivTangentBundleProd_symm_apply_proj]
  dsimp only
  -- The tangent map of the dilation sends the unit vector at `(1, z)` to the Euler field at `z`,
  -- by the chain rule along the line `t ↦ (t, z)`.
  have hline : HasMFDerivAt 𝓘(𝕜) (𝓘(𝕜).prod (I.prod 𝓘(𝕜, F))) (fun t : 𝕜 ↦ (t, z)) 1
      (ContinuousLinearMap.inl 𝕜 𝕜 (E × F)) :=
    (hasMFDerivAt_id 1).prodMk (hasMFDerivAt_const z 1)
  have hv := mfderiv_comp_apply_of_eq (1 : 𝕜) ((hΦ (1, z)).mdifferentiableAt (by simp))
    hline.mdifferentiableAt rfl (1 : 𝕜)
  rw [hline.mfderiv] at hv
  -- By definition of `Φ`, its composite with the line `t ↦ (t, z)` is the line `t ↦ t • z`,
  -- whose velocity at `t = 1` is the Euler field by definition; and `inl 1 = (1, 0)` by
  -- definition of `ContinuousLinearMap.inl`. (`rw` cannot perform these steps, because the
  -- tangent spaces involved are only definitionally equal to their model vector spaces.)
  have hE : vectorBundleEulerField I z =
      mfderiv (𝓘(𝕜).prod (I.prod 𝓘(𝕜, F))) (I.prod 𝓘(𝕜, F)) Φ (1, z) (1, 0) :=
    hv
  exact TotalSpace.ext (by simp [Φ]) (heq_of_eq hE)

end General

/-! ### The flow of the Euler vector field -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- *The flow of the Euler vector field is fibre dilation.* For every vector {lean}`z` of a real
vector bundle, the curve $`t \mapsto e^t \cdot z` is an integral curve of the Euler vector field. -/
theorem isMIntegralCurve_vectorBundleEulerField (z : TotalSpace F V) :
    IsMIntegralCurve (fun t : ℝ ↦ (⟨z.proj, Real.exp t • z.snd⟩ : TotalSpace F V))
      (vectorBundleEulerField I) := by
  intro t
  rw [vectorBundleEulerField_eq_trivializationAt]
  have h := z.hasMFDerivAt_smul_curve (IB := I) (Real.hasDerivAt_exp t)
  rwa [← TotalSpace.trivializationAt_smul_snd] at h

/-- *The Euler vector field is complete*: through every vector $`z` of a real vector bundle, the
fibre dilation $`t \mapsto e^t \cdot z` is an integral curve defined for all time. -/
theorem isCompleteVectorField_vectorBundleEulerField :
    IsCompleteVectorField (vectorBundleEulerField (F := F) (V := V) I) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun z ↦
    ⟨_, by simp, isMIntegralCurve_vectorBundleEulerField z⟩

/-- *The flow of the Euler vector field is fibre dilation.* At time {lean}`t` the flow of the Euler
vector field of a real vector bundle is $`z \mapsto e^t \cdot z`. -/
@[simp high]
theorem flowOf_vectorBundleEulerField [IsManifold (I.prod 𝓘(ℝ, F)) 1 (TotalSpace F V)]
    [T2Space (TotalSpace F V)] [BoundarylessManifold (I.prod 𝓘(ℝ, F)) (TotalSpace F V)] (t : ℝ)
    (z : TotalSpace F V) :
    flowOf (vectorBundleEulerField I) t z = ⟨z.proj, Real.exp t • z.snd⟩ := by
  have h := flowOf_eq_of_isMIntegralCurve (contMDiff_vectorBundleEulerField (I := I) (m := 1))
    (isMIntegralCurve_vectorBundleEulerField z) t
  simp only [Real.exp_zero, one_smul] at h
  exact h

end Real

end TauCeti
