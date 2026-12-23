/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic
import TauCeti.Geometry.Manifold.DeRham.CompactSupport
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal adjoint of Taubes's complex-linear deformation operator

On an oriented Riemannian four-manifold $`(M, g, o)` with a compatible almost complex structure
$`J`, Taubes's complex-linear deformation operator is the complex-linear part

$`\delta_{\omega} = (\delta_0 - J' \circ \delta_0 \circ J_1) / 2`

of $`\delta_0 a = (-d^* a, \sqrt{2} (da)^+)`
({name}`TauCeti.SeibergWitten.complexDeformationOperator`), and the straight path
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`
({name}`TauCeti.SeibergWitten.deformationHomotopy`) joins the two through operators with the
principal symbol of $`\delta_0`. Orienting $`\det \delta_{\omega}` complexly and transporting that
orientation along $`\delta_t` uses the cokernels of these operators, modelled by the kernels of
their formal adjoints. This file constructs those adjoints.

Both complex structures are orthogonal: $`J_1` on one-forms pointwise
({name}`TauCeti.SmoothAlmostComplexStructure.alternatingFormInner_covectorComplexStructure`) and
$`J'` on $`\Omega^0(M) \times \Omega^+(M)` pointwise
({name}`TauCeti.SeibergWitten.inner_deformationTargetComplexStructure`), so both are skew-adjoint.
The formal adjoint of $`J' \circ \delta_0 \circ J_1` is therefore $`J_1 \circ \delta_0^* \circ J'`,
and the formal adjoint of $`\delta_{\omega}` is the complex-linear part of $`\delta_0^*` for the
reversed pair $`(J', J_1)`,

$`\delta_{\omega}^* = (\delta_0^* - J_1 \circ \delta_0^* \circ J') / 2`

({forward}`TauCeti.SeibergWitten.complexDeformationFormalAdjoint`). It is complex linear
({forward}`TauCeti.SeibergWitten.isComplexLinearMap_complexDeformationFormalAdjoint`), so its kernel
is $`J'`-invariant, and the kernel of $`\delta_{\omega}` is $`J_1`-invariant. Along the path, the
formal adjoint of $`\delta_t` is $`(1 - t) \delta_0^* + t \delta_{\omega}^*`
({forward}`TauCeti.SeibergWitten.deformationHomotopyFormalAdjoint`).

On a closed manifold these are formal adjoints for the $`L^2` pairings, with the target pairing
ordered as the scalar pairing followed by the self-dual pairing, as in Green's formula for
$`\delta_0`
({name (full := TauCeti.SeibergWitten.integralTopForm_inner_asdDeformationOperator_eq_inner_asdDeformationFormalAdjoint)}`integralTopForm_inner_asdDeformationOperator_eq_inner_asdDeformationFormalAdjoint`).
In particular a smooth target pair is $`L^2`-orthogonal to the range of $`\delta_t` exactly when the
formal adjoint of $`\delta_t` annihilates it
({forward}`TauCeti.SeibergWitten.forall_integralTopForm_inner_deformationHomotopy_eq_zero_iff`).
These are identities on smooth forms: no Sobolev completion, closed range or Fredholm property is
asserted.

## Main definitions

* {forward}`TauCeti.SeibergWitten.complexDeformationFormalAdjoint`: the formal adjoint
  $`\delta_{\omega}^* = \operatorname{complexLinearPart}(J', J_1, \delta_0^*)` of
  $`\delta_{\omega}`.
* {forward}`TauCeti.SeibergWitten.deformationHomotopyFormalAdjoint`: the formal adjoint
  $`(1 - t) \delta_0^* + t \delta_{\omega}^*` of $`\delta_t`.

## Main results

* {forward}`TauCeti.SeibergWitten.isComplexLinearMap_complexDeformationFormalAdjoint`:
  $`\delta_{\omega}^*` is $`(J', J_1)`-complex linear.
* {forward (full := TauCeti.SeibergWitten.integralTopForm_inner_complexDeformationOperator_eq_inner_complexDeformationFormalAdjoint)}`integralTopForm_inner_complexDeformationOperator_eq_inner_complexDeformationFormalAdjoint`
  and
  {forward (full := TauCeti.SeibergWitten.integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint)}`integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint`,
  in TauCeti.SeibergWitten: Green's formulas for $`\delta_{\omega}` and $`\delta_t` on a closed
  four-manifold.
* {forward}`TauCeti.SeibergWitten.forall_integralTopForm_inner_complexDeformationOperator_eq_zero_iff`
  and {forward}`TauCeti.SeibergWitten.forall_integralTopForm_inner_deformationHomotopy_eq_zero_iff`:
  the smooth annihilators of the ranges of $`\delta_{\omega}` and $`\delta_t` are the kernels of
  their formal adjoints.
* {forward (full := TauCeti.SeibergWitten.complexDeformationOperator_covectorComplexStructure_eq_zero_iff)}`complexDeformationOperator_covectorComplexStructure_eq_zero_iff`
  and
  {forward (full := TauCeti.SeibergWitten.complexDeformationFormalAdjoint_deformationTargetComplexStructure_eq_zero_iff)}`complexDeformationFormalAdjoint_deformationTargetComplexStructure_eq_zero_iff`,
  in TauCeti.SeibergWitten: the kernels of $`\delta_{\omega}` and $`\delta_{\omega}^*` are invariant
  under $`J_1` and $`J'`.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Real
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
  (hJo : J.IsCompatibleOrientation o)

/-- *The formal adjoint of Taubes's complex-linear deformation operator*
$`\delta_{\omega}^* = \operatorname{complexLinearPart}(J', J_1, \delta_0^*) = (\delta_0^* - J_1 \circ \delta_0^* \circ J') / 2`,
from $`\Omega^0(M) \times \Omega^+(M)` to smooth one-forms. -/
def complexDeformationFormalAdjoint :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) →ₗ[ℝ]
      SmoothForm I M ℝ 1 :=
  TauCeti.complexLinearPart (deformationTargetComplexStructure o J hJo).toLinearMap
    J.covectorComplexStructure.toLinearMap (asdDeformationFormalAdjoint o)

/-- Unfolding {name}`complexDeformationFormalAdjoint` as
$`(2^{-1} : \mathbb{R}) \cdot (\delta_0^* p - J_1 (\delta_0^* (J' p)))`. -/
theorem complexDeformationFormalAdjoint_apply
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    complexDeformationFormalAdjoint o J hJo p =
      (2⁻¹ : ℝ) • (asdDeformationFormalAdjoint o p -
        J.covectorComplexStructure
          (asdDeformationFormalAdjoint o (deformationTargetComplexStructure o J hJo p))) :=
  TauCeti.complexLinearPart_apply _ _ _ p

/-- *$`\delta_{\omega}^*` is complex linear* with respect to
{lean}`deformationTargetComplexStructure o J hJo` on $`\Omega^0(M) \times \Omega^+(M)` and
{lean}`J.covectorComplexStructure` on $`\Omega^1(M)`. -/
theorem isComplexLinearMap_complexDeformationFormalAdjoint :
    IsComplexLinearMap (deformationTargetComplexStructure o J hJo) J.covectorComplexStructure
      (complexDeformationFormalAdjoint o J hJo) :=
  (isComplexLinearMap_iff_isComplexLinear _ _ _).mpr <|
    TauCeti.isComplexLinear_complexLinearPart
      (deformationTargetComplexStructure o J hJo).square_neg J.covectorComplexStructure.square_neg
      (asdDeformationFormalAdjoint o)

/-- *The formal adjoint of the deformation homotopy* $`(1 - t) \delta_0^* + t \delta_{\omega}^*`,
the formal adjoint of $`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`. -/
def deformationHomotopyFormalAdjoint (t : ℝ) :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) →ₗ[ℝ]
      SmoothForm I M ℝ 1 :=
  (1 - t) • asdDeformationFormalAdjoint o + t • complexDeformationFormalAdjoint o J hJo

/-- Unfolding {name}`deformationHomotopyFormalAdjoint` as
$`(1 - t) \cdot \delta_0^* p + t \cdot \delta_{\omega}^* p`. -/
theorem deformationHomotopyFormalAdjoint_apply (t : ℝ)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    deformationHomotopyFormalAdjoint o J hJo t p =
      (1 - t) • asdDeformationFormalAdjoint o p + t • complexDeformationFormalAdjoint o J hJo p :=
  (rfl)

@[simp]
theorem deformationHomotopyFormalAdjoint_zero :
    deformationHomotopyFormalAdjoint o J hJo 0 = asdDeformationFormalAdjoint o := by
  simp [deformationHomotopyFormalAdjoint]

@[simp]
theorem deformationHomotopyFormalAdjoint_one :
    deformationHomotopyFormalAdjoint o J hJo 1 = complexDeformationFormalAdjoint o J hJo := by
  simp [deformationHomotopyFormalAdjoint]

/-- *The kernel of $`\delta_{\omega}` is $`J_1`-invariant:* $`\delta_{\omega} (J_1 a) = 0` exactly
when $`\delta_{\omega} a = 0`. -/
theorem complexDeformationOperator_covectorComplexStructure_eq_zero_iff (a : SmoothForm I M ℝ 1) :
    complexDeformationOperator o J hJo (J.covectorComplexStructure a) = 0 ↔
      complexDeformationOperator o J hJo a = 0 :=
  (isComplexLinearMap_complexDeformationOperator o J hJo).apply_apply_eq_zero_iff a

/-- *The kernel of $`\delta_{\omega}^*` is $`J'`-invariant:* $`\delta_{\omega}^* (J' p) = 0` exactly
when $`\delta_{\omega}^* p = 0`. -/
theorem complexDeformationFormalAdjoint_deformationTargetComplexStructure_eq_zero_iff
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    complexDeformationFormalAdjoint o J hJo (deformationTargetComplexStructure o J hJo p) = 0 ↔
      complexDeformationFormalAdjoint o J hJo p = 0 :=
  (isComplexLinearMap_complexDeformationFormalAdjoint o J hJo).apply_apply_eq_zero_iff p

/-! ### Green's formulas on a closed four-manifold -/

section ClosedManifold

variable [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

/-- The $`L^2` pairing of $`\Omega^0(M) \times \Omega^+(M)`: the scalar pairing followed by the
self-dual pairing. -/
private def targetPairing
    (q p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) : ℝ :=
  integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0 (q.1.val x) (p.1.val x) •
      riemannianVolumeForm o x) +
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
      ((q.2 : SmoothForm I M ℝ 2).val x) ((p.2 : SmoothForm I M ℝ 2).val x) •
        riemannianVolumeForm o x)

/-- The $`L^2` pairing of smooth one-forms. -/
private def oneFormPairing (a b : SmoothForm I M ℝ 1) : ℝ :=
  integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1 (a.val x) (b.val x) •
    riemannianVolumeForm o x)

/-- The pointwise inner product of $`\Omega^0(M) \times \Omega^+(M)` at {lean}`x`. -/
private def targetInnerAt
    (q p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) : ℝ :=
  alternatingFormInner (TangentSpace I x) 0 (q.1.val x) (p.1.val x) +
    alternatingFormInner (TangentSpace I x) 2 ((q.2 : SmoothForm I M ℝ 2).val x)
      ((p.2 : SmoothForm I M ℝ 2).val x)

omit [BoundarylessManifold I M] [T2Space M] in
private theorem targetPairing_eq
    (q p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    targetPairing o q p =
      integralTopForm o (fun x ↦ targetInnerAt o q p x • riemannianVolumeForm o x) :=
  (integralTopForm_add_smul_of_compactSpace o (isSmoothForm_riemannianVolumeForm (n := ∞) o)
    (q.1.isSmoothForm.contMDiff_alternatingFormInner p.1.isSmoothForm).continuous
    ((q.2 : SmoothForm I M ℝ 2).isSmoothForm.contMDiff_alternatingFormInner
      (p.2 : SmoothForm I M ℝ 2).isSmoothForm).continuous).symm

omit [BoundarylessManifold I M] [T2Space M] in
/-- The target pairing is linear in its first argument. -/
private theorem targetPairing_add_smul (c₁ c₂ : ℝ)
    (q₁ q₂ p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    targetPairing o (c₁ • q₁ + c₂ • q₂) p =
      c₁ * targetPairing o q₁ p + c₂ * targetPairing o q₂ p := by
  have h₀ := SmoothForm.integralTopForm_inner_add_left o (show 0 + 4 = 2 + 2 from rfl)
    (c₁ • q₁.1) (c₂ • q₂.1) p.1 (.inr (by simp [compactlySupportedForms_eq_top]))
  have h₂ := SmoothForm.integralTopForm_inner_add_left o (show 2 + 2 = 2 + 2 from rfl)
    (c₁ • (q₁.2 : SmoothForm I M ℝ 2)) (c₂ • (q₂.2 : SmoothForm I M ℝ 2)) p.2
    (.inr (by simp [compactlySupportedForms_eq_top]))
  rw [SmoothForm.integralTopForm_inner_smul_left, SmoothForm.integralTopForm_inner_smul_left]
    at h₀ h₂
  simp only [targetPairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Submodule.coe_add, Submodule.coe_smul] at h₀ h₂ ⊢
  rw [h₀, h₂]
  ring

omit [BoundarylessManifold I M] [T2Space M] in
/-- The one-form pairing is linear in its second argument. -/
private theorem oneFormPairing_add_smul (c₁ c₂ : ℝ) (a b₁ b₂ : SmoothForm I M ℝ 1) :
    oneFormPairing o a (c₁ • b₁ + c₂ • b₂) =
      c₁ * oneFormPairing o a b₁ + c₂ * oneFormPairing o a b₂ := by
  have h := SmoothForm.integralTopForm_inner_add_left o (show 1 + 3 = 2 + 2 from rfl)
    (c₁ • b₁) (c₂ • b₂) a (.inr (by simp [compactlySupportedForms_eq_top]))
  rw [SmoothForm.integralTopForm_inner_smul_left, SmoothForm.integralTopForm_inner_smul_left]
    at h
  rw [oneFormPairing, oneFormPairing, oneFormPairing,
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o a.val
      (c₁ • b₁ + c₂ • b₂).val, h,
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o b₁.val a.val,
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o b₂.val a.val]

omit [BoundarylessManifold I M] [T2Space M] in
/-- $`J'` is skew-adjoint for the target pairing. -/
private theorem targetPairing_deformationTargetComplexStructure_left
    (q p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    targetPairing o (deformationTargetComplexStructure o J hJo q) p =
      -targetPairing o q (deformationTargetComplexStructure o J hJo p) := by
  rw [targetPairing_eq, targetPairing_eq, ← neg_one_mul, ← integralTopForm_smul]
  congr 1
  funext x
  have h : targetInnerAt o (deformationTargetComplexStructure o J hJo q) p x =
      -targetInnerAt o q (deformationTargetComplexStructure o J hJo p) x := by
    simp only [targetInnerAt, alternatingFormInner_zero_apply _ _ (0 : Fin 0 → TangentSpace I x)]
    exact inner_deformationTargetComplexStructure_left o J hJo q p x
  rw [h, Pi.smul_apply, smul_smul, neg_one_mul]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [BoundarylessManifold I M] [T2Space M] in
include hJo in
/-- $`J_1` is skew-adjoint for the one-form pairing. -/
private theorem oneFormPairing_covectorComplexStructure_left (a b : SmoothForm I M ℝ 1) :
    oneFormPairing o (J.covectorComplexStructure a) b =
      -oneFormPairing o a (J.covectorComplexStructure b) := by
  rw [oneFormPairing, oneFormPairing, ← neg_one_mul, ← integralTopForm_smul]
  congr 1
  funext x
  rw [SmoothAlmostComplexStructure.alternatingFormInner_covectorComplexStructure_left
    hJo.inner_apply_apply, Pi.smul_apply, smul_smul, neg_one_mul]

/-- Green's formula for $`\delta_0` in terms of the private pairings. -/
private theorem targetPairing_asdDeformationOperator (a : SmoothForm I M ℝ 1)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    targetPairing o (asdDeformationOperator o a) p =
      oneFormPairing o a (asdDeformationFormalAdjoint o p) :=
  integralTopForm_inner_asdDeformationOperator_eq_inner_asdDeformationFormalAdjoint o a p

/-- Green's formula for $`J' \circ \delta_0 \circ J_1`, whose formal adjoint is
$`J_1 \circ \delta_0^* \circ J'`. -/
private theorem targetPairing_conj_asdDeformationOperator (a : SmoothForm I M ℝ 1)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    targetPairing o (deformationTargetComplexStructure o J hJo
        (asdDeformationOperator o (J.covectorComplexStructure a))) p =
      oneFormPairing o a (J.covectorComplexStructure
        (asdDeformationFormalAdjoint o (deformationTargetComplexStructure o J hJo p))) := by
  rw [targetPairing_deformationTargetComplexStructure_left, targetPairing_asdDeformationOperator,
    oneFormPairing_covectorComplexStructure_left o J hJo, neg_neg]

/-- Green's formula for $`\delta_{\omega}` in terms of the private pairings. -/
private theorem targetPairing_complexDeformationOperator (a : SmoothForm I M ℝ 1)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    targetPairing o (complexDeformationOperator o J hJo a) p =
      oneFormPairing o a (complexDeformationFormalAdjoint o J hJo p) := by
  have hδ : complexDeformationOperator o J hJo a = (2⁻¹ : ℝ) • asdDeformationOperator o a +
      (-2⁻¹ : ℝ) • deformationTargetComplexStructure o J hJo
        (asdDeformationOperator o (J.covectorComplexStructure a)) := by
    rw [complexDeformationOperator_apply]
    module
  have hδ' : complexDeformationFormalAdjoint o J hJo p =
      (2⁻¹ : ℝ) • asdDeformationFormalAdjoint o p + (-2⁻¹ : ℝ) • J.covectorComplexStructure
        (asdDeformationFormalAdjoint o (deformationTargetComplexStructure o J hJo p)) := by
    rw [complexDeformationFormalAdjoint_apply]
    module
  rw [hδ, hδ', targetPairing_add_smul, oneFormPairing_add_smul,
    targetPairing_asdDeformationOperator, targetPairing_conj_asdDeformationOperator]

/-- *Green's formula for $`\delta_{\omega}` and $`\delta_{\omega}^*`* on a closed four-manifold,
with the target pairing ordered as the scalar pairing followed by the self-dual pairing. -/
theorem integralTopForm_inner_complexDeformationOperator_eq_inner_complexDeformationFormalAdjoint
    (a : SmoothForm I M ℝ 1)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
      ((complexDeformationOperator o J hJo a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
      (((complexDeformationOperator o J hJo a).2 : SmoothForm I M ℝ 2).val x)
      ((p.2 : SmoothForm I M ℝ 2).val x) • riemannianVolumeForm o x) =
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
      (a.val x) ((complexDeformationFormalAdjoint o J hJo p).val x) •
        riemannianVolumeForm o x) :=
  -- The two sides are `targetPairing` and `oneFormPairing` unfolded.
  targetPairing_complexDeformationOperator o J hJo a p

/-- *Green's formula for $`\delta_t` and its formal adjoint*
$`(1 - t) \delta_0^* + t \delta_{\omega}^*` on a closed four-manifold, with the target pairing
ordered as the scalar pairing followed by the self-dual pairing. -/
theorem integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint
    (t : ℝ) (a : SmoothForm I M ℝ 1)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
      ((deformationHomotopy o J hJo t a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
      (((deformationHomotopy o J hJo t a).2 : SmoothForm I M ℝ 2).val x)
      ((p.2 : SmoothForm I M ℝ 2).val x) • riemannianVolumeForm o x) =
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
      (a.val x) ((deformationHomotopyFormalAdjoint o J hJo t p).val x) •
        riemannianVolumeForm o x) := by
  -- The two sides are `targetPairing` and `oneFormPairing` unfolded.
  change targetPairing o _ p = oneFormPairing o a _
  have h : deformationHomotopy o J hJo t a =
      (1 - t) • asdDeformationOperator o a + t • complexDeformationOperator o J hJo a := by
    rw [deformationHomotopy_eq_add_smul_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    module
  rw [h, deformationHomotopyFormalAdjoint_apply, targetPairing_add_smul, oneFormPairing_add_smul,
    targetPairing_asdDeformationOperator, targetPairing_complexDeformationOperator]

/-- *The smooth annihilator of the range of $`\delta_t`* on a closed four-manifold is the kernel of
its formal adjoint $`(1 - t) \delta_0^* + t \delta_{\omega}^*`. This does not assert closed range or
regularity of distributional annihilators. -/
theorem forall_integralTopForm_inner_deformationHomotopy_eq_zero_iff (t : ℝ)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (∀ a : SmoothForm I M ℝ 1,
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
        ((deformationHomotopy o J hJo t a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        (((deformationHomotopy o J hJo t a).2 : SmoothForm I M ℝ 2).val x)
        ((p.2 : SmoothForm I M ℝ 2).val x) • riemannianVolumeForm o x) = 0) ↔
      deformationHomotopyFormalAdjoint o J hJo t p = 0 := by
  simp_rw [integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint]
  refine ⟨fun h ↦ ?_, fun h a ↦ ?_⟩
  · exact (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o
      (show 1 + 3 = 2 + 2 from rfl) (by simp [compactlySupportedForms_eq_top])).mp
        (h (deformationHomotopyFormalAdjoint o J hJo t p))
  · simp only [h, ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.map_zero, zero_smul]
    exact integralTopForm_zero o

/-- *The smooth annihilator of the range of $`\delta_{\omega}`* on a closed four-manifold is the
kernel of $`\delta_{\omega}^*`. This does not assert closed range or regularity of distributional
annihilators. -/
theorem forall_integralTopForm_inner_complexDeformationOperator_eq_zero_iff
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (∀ a : SmoothForm I M ℝ 1,
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
        ((complexDeformationOperator o J hJo a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        (((complexDeformationOperator o J hJo a).2 : SmoothForm I M ℝ 2).val x)
        ((p.2 : SmoothForm I M ℝ 2).val x) • riemannianVolumeForm o x) = 0) ↔
      complexDeformationFormalAdjoint o J hJo p = 0 := by
  simpa using forall_integralTopForm_inner_deformationHomotopy_eq_zero_iff o J hJo 1 p

end ClosedManifold

end TauCeti.SeibergWitten
