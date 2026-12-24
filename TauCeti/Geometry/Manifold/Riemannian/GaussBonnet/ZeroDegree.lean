/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.VectorField.ZeroIndex
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Inner
import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a vector field around a nondegenerate zero of a surface

Let $`X` be a vector field on an oriented Riemannian surface $`M` with a nondegenerate zero $`p`,
and let $`(t_0, t_1)` be a frame which is continuous at $`p` and positively oriented at $`p`. Read
through an orientation-preserving parametrization $`g` with $`g(0) = p`, consider any continuous
circle-valued loop on a sufficiently small circle about $`0` satisfying the formula

$`\zeta \mapsto \langle t_0, X / \|X\| \rangle + \langle t_1, X / \|X\| \rangle i` at $`g(r \zeta)`.

Every such loop has degree {name}`TauCeti.zeroSign` applied to $`I`, $`X` and $`p`, the sign of the
determinant of the derivative of $`X` at $`p`
({forward}`TauCeti.eventually_degree_toBasedLoop_eq_zeroSign`). So the index of a nondegenerate
zero, defined by the sign of the Jacobian, is the winding number of the field around the zero,
measured by any such loop in a positively oriented frame.

The frame coefficients $`c = \langle t_0, X \rangle + \langle t_1, X \rangle i` of $`X`, composed
with $`g`, form a map of the plane vanishing at $`0`. The metric-pairing product rule at a zero
({name}`MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero`) gives the derivative
of $`c \circ g` as $`A \circ DX \circ dg`, where $`DX` is the linearization of $`X` at $`p`, its
chart derivative {name}`TauCeti.vectorFieldChartDerivative` of $`X` at $`p`
({name}`TauCeti.sectionLinearization_apply_eq_vectorFieldChartDerivative`), and
$`A(v) = \langle t_0(p), v \rangle + \langle t_1(p), v \rangle i`. Only continuity of the frame and
metric enters this rule. The determinant is $`\det DX` times the determinant of $`dg` read in the
frame at $`p`. The second factor is positive, because $`g` preserves orientation and the frame is
positively oriented. The planar theorem
{name (scope := "TauCeti.Analysis.Complex.NondegenerateZeroDegree")}`HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det`,
in its form for sections
({name}`MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero`), then computes the
degree of the direction loops of $`c \circ g`. These are the loops above: such a loop is
$`c / \|X\|` along the circle and has norm one, which forces $`\|c\| = \|X\|` there.

This is the step of Chern's proof of the Gauss–Bonnet theorem that identifies the integral of the
angle form around a zero of $`X`, $`-2\pi` times the degree of this loop
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.Winding")}`TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_two_pi_mul_degree`),
with $`-2\pi` times the index {name}`TauCeti.zeroSign` applied to $`I`, $`X` and $`p` that the
Poincaré–Hopf theorem sums
({name (scope := "TauCeti.Geometry.Manifold.Morse.PoincareHopf")}`TauCeti.IsMorse.finsum_sign_det_vectorFieldChartDerivative_mgradient`).

## Main results

* {forward}`TauCeti.eventually_degree_toBasedLoop_eq_zeroSign`: around a nondegenerate zero $`p` of
  a vector field on an oriented Riemannian surface, the loops of directions of the field in a
  positively oriented frame, whenever these continuous circle-valued loops exist, have degree
  $`\operatorname{zeroSign}(I, X, p)`.

## References

* J. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia, 1965,
  §6 (the index of a nondegenerate zero is the sign of the determinant).
* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Springer, 2018, Chapter 9.
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable {t : Fin 2 → (x : M) → TangentSpace I x} {p : M}

/-! ### The degree around a nondegenerate zero -/

/-- Positivity of the frame-coefficient determinant used in the zero-index comparison. -/
private theorem det_framePairing_comp_pos (o : Manifold.Orientation I M (Fin 2))
    (hor : 0 < riemannianVolumeForm o p ![t 0 p, t 1 p])
    (D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] TangentSpace I p)
    (hD : Orientation.map (Fin 2) D.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation = o.orientationAt p) :
    let B : ℂ ≃ₗ[ℝ] E := Complex.orthonormalBasisOneI.repr.toLinearEquiv.trans D.toLinearEquiv
    let A := (innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
      (innerSL ℝ (t 1 p)).smulRight Complex.I
    0 < LinearMap.det (A.toLinearMap ∘ₗ (B : ℂ →ₗ[ℝ] E)) := by
  classical
  let := o.fact_finrank_tangentSpace p
  let B : ℂ ≃ₗ[ℝ] E := Complex.orthonormalBasisOneI.repr.toLinearEquiv.trans D.toLinearEquiv
  let A := (innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
    (innerSL ℝ (t 1 p)).smulRight Complex.I
  let N := A.toLinearMap ∘ₗ (B : ℂ →ₗ[ℝ] E)
  -- Name the map in the conclusion before rewriting through its tangent-space instances.
  change 0 < LinearMap.det N
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map D.toLinearEquiv
  have hb : b.orientation = o.orientationAt p := by
    simpa [b, Module.Basis.orientation_map] using hD
  have hvol : 0 < (o.orientationAt p).areaForm (D (Complex.orthonormalBasisOneI.repr 1))
      (D (Complex.orthonormalBasisOneI.repr Complex.I)) := by
    have he : ![D (Complex.orthonormalBasisOneI.repr 1),
        D (Complex.orthonormalBasisOneI.repr Complex.I)] = b := by
      ext i : 1
      fin_cases i
      · simpa [b, EuclideanSpace.basisFun_apply] using
          congrArg D (Complex.orthonormalBasisOneI.repr_self 0)
      · simpa [b, EuclideanSpace.basisFun_apply] using
          congrArg D (Complex.orthonormalBasisOneI.repr_self 1)
    rw [Orientation.areaForm_to_volumeForm, he]
    exact Orientation.volumeForm_apply_pos_iff.2 hb
  have h := (o.orientationAt p).areaForm_mul_areaForm (t 0 p) (t 1 p)
    (D (Complex.orthonormalBasisOneI.repr 1))
    (D (Complex.orthonormalBasisOneI.repr Complex.I))
  have htpos : 0 < (o.orientationAt p).areaForm (t 0 p) (t 1 p) := by
    simpa [Orientation.areaForm_to_volumeForm, riemannianVolumeForm_apply] using hor
  have hdet : LinearMap.det (N : ℂ →ₗ[ℝ] ℂ) =
      (o.orientationAt p).areaForm (t 0 p) (t 1 p) *
        (o.orientationAt p).areaForm (D (Complex.orthonormalBasisOneI.repr 1))
          (D (Complex.orthonormalBasisOneI.repr Complex.I)) := by
    rw [h, ← LinearMap.det_toMatrix Complex.basisOneI]
    simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply]
    simp only [Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    -- Evaluate the coefficient map through the model/tangent-space module instances.
    change (A (B 1)).re * (A (B Complex.I)).im -
      (A (B Complex.I)).re * (A (B 1)).im = _
    have hA (v : E) : A v = (inner ℝ (t 0 p) v : ℂ) +
        inner ℝ (t 1 p) v * Complex.I := by
      -- The coefficient map uses the tangent-space module instance.
      change (inner ℝ (t 0 p) v : ℝ) • (1 : ℂ) +
        inner ℝ (t 1 p) v • Complex.I = _
      simp [Complex.real_smul]
    simp [hA, B]
    rfl
  rw [hdet]
  exact mul_pos htpos hvol

/-- *The sign of the derivative of the frame coefficients.* Let the frame {lean}`t` be positively
oriented at {lean}`p`, and let $`D : \mathbb{R}^2 \simeq T_p M` preserve orientation. If
$`Dh = D \circ e` for the identification $`e` of $`\mathbb{C}` with $`\mathbb{R}^2` by
{name}`Complex.orthonormalBasisOneI`, then for every endomorphism {lean}`K` of the model space, the
map $`w \mapsto \langle t_0(p), K(Dh(w)) \rangle + \langle t_1(p), K(Dh(w)) \rangle i` has
determinant of the sign of $`\det K`. -/
private theorem sign_det_frameCoeff_comp (o : Manifold.Orientation I M (Fin 2))
    (hor : 0 < riemannianVolumeForm o p ![t 0 p, t 1 p])
    (D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] TangentSpace I p)
    (hD : Orientation.map (Fin 2) D.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation = o.orientationAt p)
    (K : E →L[ℝ] E) {Dh : ℂ →L[ℝ] E}
    (hDh : ∀ w, Dh w = D (Complex.orthonormalBasisOneI.repr w)) :
    SignType.sign (((innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
      (innerSL ℝ (t 1 p)).smulRight Complex.I).comp (K.comp Dh)).det =
      SignType.sign (LinearMap.det (K : E →ₗ[ℝ] E)) := by
  classical
  let B : ℂ ≃ₗ[ℝ] E := Complex.orthonormalBasisOneI.repr.toLinearEquiv.trans D.toLinearEquiv
  let A := (innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
    (innerSL ℝ (t 1 p)).smulRight Complex.I
  let N := A.toLinearMap ∘ₗ (B : ℂ →ₗ[ℝ] E)
  have hNpos : 0 < LinearMap.det N := det_framePairing_comp_pos o hor D hD
  have hL : ((A.comp (K.comp Dh)) : ℂ →ₗ[ℝ] ℂ) =
      N ∘ₗ ((B.symm : E →ₗ[ℝ] ℂ) ∘ₗ (K : E →ₗ[ℝ] E) ∘ₗ (B : ℂ →ₗ[ℝ] E)) := by
    ext w
    -- Expose evaluation of N = A ∘ B through the linear-map coercions to cancel B ∘ B⁻¹.
    change A (K (Dh w)) = A (B (B.symm (K (B w))))
    rw [B.apply_symm_apply, hDh]
    rfl
  have hconj := LinearMap.det_conj (K : E →ₗ[ℝ] E) B.symm
  simp only [LinearEquiv.symm_symm] at hconj
  rw [ContinuousLinearMap.det, hL, LinearMap.det_comp,
    hconj, sign_mul, sign_pos hNpos, one_mul]

/-- *The degree of a vector field around a nondegenerate zero is its index.* Let {lean}`o` orient a
surface {lean}`M` with a continuous Riemannian metric, and let {lean}`X` be a vector field with a
nondegenerate zero {lean}`p`, {lean}`zeroDet I X p ≠ 0`. Let $`(t_0, t_1)` be a frame continuous at
{lean}`p`, and positively oriented at {lean}`p`, and let $`g : \mathbb{R}^2 \to M` preserve
orientation at $`0` with {lean}`g 0 = p`. Then for every small $`r > 0`, every loop $`d` of
directions of {lean}`X` in the frame {lean}`t` along the circle of radius $`r`,

$`d(\zeta) = \langle t_0, X / \|X\| \rangle + \langle t_1, X / \|X\| \rangle i` at $`g(r \zeta)`,

where $`\mathbb{C}` is identified with $`\mathbb{R}^2` by {name}`Complex.orthonormalBasisOneI`, has
degree {lean}`zeroSign I X p`. This conclusion is conditional on the existence of $`d`. Such loops
exist for small $`r` when {lean}`g` is continuous on a neighborhood of $`0`, {lean}`X` and {lean}`t`
are continuous near {lean}`p`, and {lean}`t` is orthonormal there, since a nondegenerate zero is
isolated ({name}`TauCeti.eventually_ne_zero_of_zeroDet_ne_zero`). -/
theorem eventually_degree_toBasedLoop_eq_zeroSign [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 2)) {X : (x : M) → TangentSpace I x} (hXp : X p = 0)
    (hdet : zeroDet I X p ≠ 0) (ht : ∀ i, ContinuousAt (fun x ↦ (t i x : TangentBundle I M)) p)
    (hor : 0 < riemannianVolumeForm o p ![t 0 p, t 1 p])
    {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg₀ : g 0 = p) (hg : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d : C(Circle, Circle), (∀ ζ : Circle,
      (d ζ : ℂ) = inner ℝ (t 0 (g (Complex.orthonormalBasisOneI.repr (r * ζ))))
          (‖X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))) +
        inner ℝ (t 1 (g (Complex.orthonormalBasisOneI.repr (r * ζ))))
          (‖X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))) * Complex.I) →
      Circle.degree d.toBasedLoop = zeroSign I X p := by
  subst hg₀
  set e := Complex.orthonormalBasisOneI.repr
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (by simpa using o.card_eq.symm)
  have hX := mdifferentiableAt_of_zeroDet_ne_zero hdet
  -- `dg ∘ e = D ∘ e`, where `D` preserves orientation.
  obtain ⟨D, hDc, hDo⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hg
  rw [Manifold.Orientation.orientationAt_euclideanSpace] at hDo
  set Dh := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g 0).comp
    (e.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
  have hDh (w : ℂ) : Dh w = D (e w) := by
    simp only [Dh, ← hDc]
    -- `D ∘ e` applied to `w`; the composition lemmas do not fire through the tangent-space
    -- instances of `TangentSpace I (g 0)`, which is the model space `E` by definition.
    rfl
  -- The frame coefficients `c` of `X` along `g ∘ e` have derivative `L` at `0`.
  set L : ℂ →L[ℝ] ℂ := ((innerSL ℝ (t 0 (g 0))).smulRight (1 : ℂ) +
    (innerSL ℝ (t 1 (g 0))).smulRight Complex.I).comp
    ((vectorFieldChartDerivative I X (g 0)).toContinuousLinearMap.comp Dh)
  have hL (w : ℂ) : L w = ((innerSL ℝ (t 0 (g 0))).smulRight (1 : ℂ) +
      (innerSL ℝ (t 1 (g 0))).smulRight Complex.I) (sectionLinearization (F := E) I id X (g 0)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g 0 (e w))) := by
    -- The linearization of `X` is its chart derivative.
    rw [sectionLinearization_apply_eq_vectorFieldChartDerivative]
    rfl
  -- `det L` has the sign of `zeroDet I X (g 0)`.
  have hsign : SignType.sign L.det = SignType.sign (zeroDet I X (g 0)) := by
    rw [sign_det_frameCoeff_comp o hor D hDo _ hDh,
      zeroDet_eq_det_vectorFieldChartDerivative]
    rfl
  have hL₀ : L.det ≠ 0 := by
    rwa [← sign_ne_zero, hsign, sign_ne_zero]
  -- Small direction loops of `X` in the frame have degree `sign (det L)`. The bundle argument is
  -- not inferred through `TangentSpace`, so it is given before the hypotheses.
  have hdeg := (MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero (F := E)
    (V := fun x : M ↦ TangentSpace I x) (σ := X) (p := g 0)) hX hXp ht
    (mdifferentiableAt_of_isInvertible_mfderiv hg.isInvertible_mfderiv) rfl hL hL₀
  filter_upwards [hdeg] with r hr d hd
  rw [zeroSign_eq_sign hdet, ← hsign]
  exact hr d hd

end TauCeti
