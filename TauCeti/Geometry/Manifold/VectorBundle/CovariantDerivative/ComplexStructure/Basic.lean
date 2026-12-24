/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex-linear part of a connection

Let $`V` be a real vector bundle with a complex structure $`J`, a section of
$`\operatorname{End}(V)` with $`J^2 = -1`, and let $`\nabla` be a covariant derivative on $`V`. In
general $`J` is not parallel, and $`\nabla_v (J \sigma) - J \nabla_v \sigma = (\nabla_v J) \sigma`
measures the failure of $`\nabla` to be complex linear. The *complex-linear part* of $`\nabla` is
the connection

$`\nabla^c_v \sigma = \nabla_v \sigma - (1 / 2) J (\nabla_v J) \sigma`

({forward}`CovariantDerivative.complexLinearPart`). Where $`J` is differentiable it is the average
of $`\nabla` and its conjugate by $`J`,
$`\nabla^c_v \sigma = (\nabla_v \sigma - J \nabla_v (J \sigma)) / 2`
({forward}`CovariantDerivative.complexLinearPart_apply_eq`), the formula of the complex-linear part
$`(F - J F J) / 2` of a real-linear map $`F`. It has the following properties.

* $`J` is parallel for $`\nabla^c`, equivalently $`\nabla^c` is complex linear:
  $`\nabla^c_v (J \sigma) = J \nabla^c_v \sigma`
  ({forward}`CovariantDerivative.complexLinearPart_apply_comm`,
  {forward}`CovariantDerivative.hom_complexLinearPart_eq_zero`).
* $`\nabla^c = \nabla` exactly when $`J` is already parallel for $`\nabla`
  ({forward}`CovariantDerivative.complexLinearPart_eq_self_iff`).
* The difference $`\nabla^c - \nabla = -(1 / 2) J (\nabla J)` anticommutes with $`J`
  ({forward}`CovariantDerivative.difference_complexLinearPart_apply_anticomm`). Conversely, every
  connection for which $`J` is parallel and whose difference from $`\nabla` anticommutes with $`J`
  agrees with $`\nabla^c` on differentiable sections
  ({forward}`CovariantDerivative.apply_eq_complexLinearPart_apply`). The anticommutation comes from
  that of $`\nabla J` with $`J` ({forward}`CovariantDerivative.hom_apply_apply_anticomm`), the
  derivative of $`J^2 = -1`.
* If $`V` carries a metric for which $`\nabla` is metric and $`J` is orthogonal, equivalently
  skew-adjoint, then $`\nabla J` is skew-adjoint
  ({name}`CovariantDerivative.IsMetricCompatible.inner_hom_eq_neg`) and $`\nabla^c` is again metric
  ({forward}`CovariantDerivative.IsMetricCompatible.complexLinearPart`). So $`\nabla^c` is a
  Hermitian connection on the complex vector bundle $`(V, J)` with the Hermitian metric induced by
  the real one.
* If $`\nabla` and $`J` are smooth, so is $`\nabla^c`
  ({forward}`CovariantDerivative.contMDiffCovariantDerivative_complexLinearPart`).

For the tangent bundle of an almost Hermitian manifold, its almost complex structure and the
Levi-Civita connection, $`\nabla^c` is the first canonical Hermitian connection, whose difference
from the Levi-Civita connection is the intrinsic torsion $`-(1 / 2) J (\nabla J)`. No integrability
of $`J` and no torsion condition on $`\nabla` are assumed. In Taubes's analysis of the
Seiberg–Witten equations on a symplectic four-manifold, the canonical connection on the
anticanonical line is the one induced by this Hermitian connection.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. II, Chapter IX,
  Section 3 (almost complex connections).
* P. Gauduchon, _Hermitian connections and Dirac operators_, Boll. Un. Mat. Ital. B (7) 11
  (1997), 257–288.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1
  (1994), 809–822.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)

/-- The *complex-linear part* $`\nabla^c_v \sigma = \nabla_v \sigma - (1 / 2) J (\nabla_v J) \sigma`
of a covariant derivative $`\nabla` with respect to a section {lean}`J` of $`\operatorname{End}(V)`.
When {lean}`J` is a complex structure, {lean}`J` is parallel for $`\nabla^c`
({forward}`CovariantDerivative.hom_complexLinearPart_eq_zero`). -/
def complexLinearPart : CovariantDerivative I F V :=
  cov.addOneForm fun x ↦
    letI := (VectorBundle.continuousLinearEquivAt ℝ F V x).isNormableSpace
    letI := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
    ((ContinuousLinearMap.postcomp (V x) ((-(2⁻¹ : ℝ)) • J x)).comp (cov.hom cov J x)).flip

/-- The defining formula of the complex-linear part. -/
@[simp]
theorem complexLinearPart_apply (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.complexLinearPart J σ x v = cov σ x v - (2⁻¹ : ℝ) • J x (cov.hom cov J x v (σ x)) := by
  simp [complexLinearPart, sub_eq_add_neg]

variable {cov J}

/-- An endomorphism squaring to $`-1` sends {lean}`T (T w)` to $`-w`. -/
private theorem apply_apply_eq_neg_of_comp_eq_neg_id {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] {T : W →L[ℝ] W}
    (h : T.comp T = -ContinuousLinearMap.id ℝ W) (w : W) : T (T w) = -w := by
  simpa using DFunLike.congr_fun h w

/-- The induced connection on $`\operatorname{End}(V)` differentiates $`J^2 = -1` to
$`(\nabla J) J = -J (\nabla J)`. -/
theorem hom_apply_apply_anticomm {x : M}
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y))
    (v : TangentSpace I x) (u : V x) :
    cov.hom cov J x v (J x u) = -J x (cov.hom cov J x v u) := by
  have hs : MDiffAt (T% (extend F u)) x := mdifferentiableAt_extend ..
  have hJJs : (fun y ↦ J y (J y (extend F u y))) = -extend F u := by
    funext y
    exact apply_apply_eq_neg_of_comp_eq_neg_id (hJ2 y) _
  have h₁ := hom_apply cov cov hJ (hJ.clm_bundle_apply hs) v
  have h₂ := hom_apply cov cov hJ hs v
  simp only [extend_apply_self] at h₁ h₂
  rw [h₁, h₂, hJJs, cov.isCovariantDerivativeOnUniv.neg hs, (J x).map_sub,
    apply_apply_eq_neg_of_comp_eq_neg_id (hJ2 x), neg_apply]
  abel

/-- Where {lean}`J` is a complex structure differentiable at {lean}`x`, the complex-linear part of
$`\nabla` is the average of $`\nabla` and its conjugate $`-J \nabla J`:
$`\nabla^c_v \sigma = (\nabla_v \sigma - J \nabla_v (J \sigma)) / 2`. -/
theorem complexLinearPart_apply_eq {x : M}
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : (J x).comp (J x) = -ContinuousLinearMap.id ℝ (V x))
    {σ : Π x : M, V x} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov.complexLinearPart J σ x v =
      (2⁻¹ : ℝ) • (cov σ x v - J x (cov (fun y ↦ J y (σ y)) x v)) := by
  rw [complexLinearPart_apply, hom_apply cov cov hJ hσ, (J x).map_sub,
    apply_apply_eq_neg_of_comp_eq_neg_id hJ2]
  module

/-- *The complex-linear part is complex linear.* If {lean}`J` is a complex structure differentiable
at {lean}`x`, then $`\nabla^c_v (J \sigma) = J \nabla^c_v \sigma` for every section {lean}`σ`
differentiable at {lean}`x`.
-/
theorem complexLinearPart_apply_comm {x : M}
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y))
    {σ : Π x : M, V x} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov.complexLinearPart J (fun y ↦ J y (σ y)) x v = J x (cov.complexLinearPart J σ x v) := by
  have h := hom_apply cov cov hJ hσ v
  rw [complexLinearPart_apply, complexLinearPart_apply, hom_apply_apply_anticomm hJ hJ2]
  simp only [map_sub, map_smul, map_neg, apply_apply_eq_neg_of_comp_eq_neg_id (hJ2 x), neg_neg]
  rw [h]
  module

/-- *{lean}`J` is parallel for the complex-linear part.* If {lean}`J` is a complex structure
differentiable at {lean}`x`, its covariant derivative for the connection induced on
$`\operatorname{End}(V)` by $`\nabla^c` vanishes at {lean}`x`. -/
theorem hom_complexLinearPart_eq_zero {x : M}
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y)) :
    (cov.complexLinearPart J).hom (cov.complexLinearPart J) J x = 0 := by
  ext v u
  rw [hom_apply_eq_extend _ _ hJ, complexLinearPart_apply_comm hJ hJ2
    (mdifferentiableAt_extend ..), sub_self, zero_apply, zero_apply]

/-- *The complex-linear part of $`\nabla` is $`\nabla` exactly when {lean}`J` is parallel for
$`\nabla`.* -/
theorem complexLinearPart_eq_self_iff
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y)) :
    cov.complexLinearPart J = cov ↔ ∀ x, cov.hom cov J x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · ext v u
    have hσ := congrArg (fun c : CovariantDerivative I F V ↦ c (extend F u) x v) h
    simp only [complexLinearPart_apply, extend_apply_self, sub_eq_self, smul_eq_zero,
      inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hσ
    simpa [hσ] using (apply_apply_eq_neg_of_comp_eq_neg_id (hJ2 x) (cov.hom cov J x v u)).symm
  · ext σ x v
    simp [h]

/-- The difference of the complex-linear part from $`\nabla` is the one-form
$`-(1 / 2) J (\nabla J)`. -/
@[simp]
theorem difference_complexLinearPart (x : M) (u : V x) (v : TangentSpace I x) :
    (cov.complexLinearPart J).difference cov x u v = -(2⁻¹ : ℝ) • J x (cov.hom cov J x v u) := by
  rw [difference_apply_eq_extend, sub_apply, complexLinearPart_apply,
    extend_apply_self]
  module

/-- The difference of the complex-linear part from $`\nabla` anticommutes with a complex structure
{lean}`J` differentiable at {lean}`x`. -/
theorem difference_complexLinearPart_apply_anticomm {x : M}
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y))
    (u : V x) (v : TangentSpace I x) :
    (cov.complexLinearPart J).difference cov x (J x u) v =
      -J x ((cov.complexLinearPart J).difference cov x u v) := by
  rw [difference_complexLinearPart, difference_complexLinearPart, hom_apply_apply_anticomm hJ hJ2]
  simp

/-- *Uniqueness of the complex-linear part.* Let {lean}`J` be a complex structure differentiable at
{lean}`x`. If {lean}`J` is parallel at {lean}`x` for a connection $`\nabla'` whose difference from
$`\nabla` anticommutes with {lean}`J` at {lean}`x`, then $`\nabla'` agrees at {lean}`x` with the
complex-linear part of $`\nabla` on every section differentiable at {lean}`x`. -/
theorem apply_eq_complexLinearPart_apply {cov' : CovariantDerivative I F V} {x : M}
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : (J x).comp (J x) = -ContinuousLinearMap.id ℝ (V x))
    (hpar : cov'.hom cov' J x = 0)
    (hanti : ∀ (u : V x) (v : TangentSpace I x),
      cov'.difference cov x (J x u) v = -J x (cov'.difference cov x u v))
    {σ : Π x : M, V x} (hσ : MDiffAt (T% σ) x) :
    cov' σ x = cov.complexLinearPart J σ x := by
  ext v
  have hJσ := hJ.clm_bundle_apply hσ
  -- `J` parallel for `∇'` gives `∇'_v (J σ) = J ∇'_v σ`.
  have h' := hom_apply cov' cov' hJ hσ v
  rw [hpar, zero_apply, zero_apply] at h'
  have hd := cov'.difference_apply cov hσ
  have hdJ := cov'.difference_apply cov hJσ
  have hdv := congrArg (fun T ↦ T v) hd
  have hdJv := congrArg (fun T ↦ T v) hdJ
  simp only [sub_apply] at hdv hdJv
  rw [hanti] at hdJv
  rw [complexLinearPart_apply, hom_apply cov cov hJ hσ]
  -- Substitute `∇' = ∇ + B` and solve `(∇J) σ = 2 J B σ` for `B σ`.
  have hB : cov' σ x v = cov σ x v + cov'.difference cov x (σ x) v := by rw [hdv]; abel
  have hBJ : cov' (fun y ↦ J y (σ y)) x v =
      cov (fun y ↦ J y (σ y)) x v - J x (cov'.difference cov x (σ x) v) := by
    rw [eq_sub_iff_add_eq] at hdJv
    rw [← hdJv]
    abel
  rw [hBJ, hB, map_add] at h'
  have hE := h'.symm
  rw [sub_eq_zero, sub_eq_iff_eq_add'] at hE
  rw [hB, hE]
  simp only [map_add, map_sub, apply_apply_eq_neg_of_comp_eq_neg_id hJ2]
  module

end General

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

/-- *The complex-linear part of a metric connection is metric.* If $`\nabla` is metric and {lean}`J`
is a skew-adjoint complex structure, equivalently an orthogonal one, differentiable everywhere, then
the complex-linear part $`\nabla^c` of $`\nabla` is metric. Since {lean}`J` is parallel for
$`\nabla^c` ({name}`CovariantDerivative.hom_complexLinearPart_eq_zero`), $`\nabla^c` is a Hermitian
connection on $`(V, J)`. -/
theorem IsMetricCompatible.complexLinearPart (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x, MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y))
    (hskew : ∀ y (u w : V y), inner ℝ (J y u) w = -inner ℝ u (J y w)) :
    (cov.complexLinearPart J).IsMetricCompatible := by
  refine (isMetricCompatible_iff_inner_difference_add_inner_difference_eq_zero hcov).2
    fun x v u w ↦ ?_
  -- The one-form `-(1 / 2) J (∇J)` is skew-adjoint because `∇J` is and anticommutes with `J`.
  have h₁ := hskew x (cov.hom cov J x v u) w
  have h₂ := hcov.inner_hom_eq_neg (hJ x) (.of_forall hskew) v u (J x w)
  rw [hom_apply_apply_anticomm (hJ x) hJ2, inner_neg_right] at h₂
  rw [difference_complexLinearPart, difference_complexLinearPart, real_inner_smul_left,
    real_inner_smul_right]
  linarith

end Metric

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

/-- The complex-linear part of a smooth connection with respect to a smooth section {lean}`J` of
$`\operatorname{End}(V)` is smooth. -/
theorem contMDiffCovariantDerivative_complexLinearPart
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x))) :
    ContMDiffCovariantDerivative (cov.complexLinearPart J) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦ ?_
    have h₁ := cov.contMDiff_apply hX (by simpa using hσ)
    have h₂ := hJ.clm_bundle_apply
      (((contMDiff_hom cov cov hJ).clm_bundle_apply hX).clm_bundle_apply (by simpa using hσ))
    refine (h₁.sub_section ((contMDiff_const (c := (2⁻¹ : ℝ))).smul_section h₂)).congr
      fun x ↦ ?_
    simp

end Smooth

end CovariantDerivative
