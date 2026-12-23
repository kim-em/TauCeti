/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex-linear Seiberg–Witten deformation operator and principal-symbol homotopy

On an oriented Riemannian four-manifold $`(M, g, o)` equipped with a smooth almost complex structure
$`J` compatible with the metric and orientation
({name}`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation`), Taubes's
Gromov–Seiberg–Witten theory compares the Atiyah–Hitchin–Singer deformation operator
$`\delta_0(a) = (-d^* a, \sqrt{2}\,(da)^+)` ({name}`TauCeti.SeibergWitten.asdDeformationOperator`)
with its complex-linear part

$`\delta_{\omega} = (\delta_0 - J' \circ \delta_0 \circ J_1) / 2`

({forward}`TauCeti.SeibergWitten.complexDeformationOperator`). Here $`J_1` acts on smooth one-forms
by $`(J_1 a)_x(v) = -a_x(J_x v)`
({name}`TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`), which intertwines with
$`J_x` on $`T_x M` under the Riesz isomorphism, and $`J'` acts on $`\Omega^0(M) \times \Omega^+(M)`
by

$`J'(g, \eta) = (-(\sqrt{2} / 2) \langle\omega, \eta\rangle, (\sqrt{2} / 2) \omega \land g - (1 / 2) D_J \eta)`

({forward}`TauCeti.SeibergWitten.deformationTargetComplexStructure`), matching the pointwise target
complex structure {name}`TauCeti.SeibergWitten.deformationSelfDualComplexStructure` on every fibre.

Because the principal symbol of $`\delta_0` is already $`(J, J')`-complex-linear at every point
({name}`TauCeti.SeibergWitten.deformationSymbol_comp_toLinearMap`), taking the complex-linear part
leaves the principal symbol unchanged: $`\delta_{\omega} - \delta_0` commutes with multiplication by
smooth functions
({forward}`TauCeti.SeibergWitten.complexDeformationOperator_sub_asdDeformationOperator_wedge`), so
it is a bundle map of order zero, and every operator along the linear homotopy
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`
({forward}`TauCeti.SeibergWitten.deformationHomotopy`) has the exact same elliptic principal symbol
as $`\delta_0` ({forward}`TauCeti.SeibergWitten.deformationHomotopy_commutator_eq`,
{forward}`TauCeti.SeibergWitten.deformationHomotopy_commutator_eq_deformationSymbol`).

## Main definitions

* {forward}`TauCeti.SeibergWitten.deformationTargetEval`: the fibrewise evaluation of
  $`\Omega^0(M) \times \Omega^+(M)` at a point, which determines an element
  ({forward}`TauCeti.SeibergWitten.ext_deformationTarget`).
* {forward}`TauCeti.SeibergWitten.deformationTargetComplexStructure`: the global almost complex
  structure $`J'` on $`\Omega^0(M) \times \Omega^+(M)`.
* {forward}`TauCeti.SeibergWitten.complexDeformationOperator`: Taubes's complex-linear operator
  $`\delta_{\omega} = \operatorname{complexLinearPart}(J_1, J', \delta_0)`.
* {forward}`TauCeti.SeibergWitten.deformationHomotopy`: the linear family
  $`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`.

## Main results

* {forward}`TauCeti.SeibergWitten.deformationTargetComplexStructure_apply_fst`,
  {forward}`TauCeti.SeibergWitten.coe_deformationTargetComplexStructure_apply_snd`, and
  {forward}`TauCeti.SeibergWitten.deformationTargetComplexStructure_apply_eq`: global component
  formulas and fibrewise identification of $`J'` with
  {name}`TauCeti.SeibergWitten.deformationComplexStructure`.
* {forward}`TauCeti.SeibergWitten.inner_deformationTargetComplexStructure` and
  {forward}`TauCeti.SeibergWitten.inner_deformationTargetComplexStructure_left`: $`J'` is pointwise
  orthogonal and skew-adjoint.
* {forward}`TauCeti.SeibergWitten.isComplexLinearMap_complexDeformationOperator`: $`\delta_{\omega}`
  is $`(J_1, J')`-complex linear.
* {forward}`TauCeti.SeibergWitten.complexDeformationOperator_sub_asdDeformationOperator_wedge`:
  $`\delta_{\omega} - \delta_0` is $`C^{\infty}(M)`-linear (an operator of order zero).
* {forward}`TauCeti.SeibergWitten.deformationHomotopy_commutator_eq` and
  {forward}`TauCeti.SeibergWitten.deformationHomotopy_commutator_eq_deformationSymbol`:
  $`[\delta_t, \cdot \land f] = [\delta_0, \cdot \land f]` evaluates fibrewise to
  {name}`TauCeti.SeibergWitten.deformationSymbol` for all $`t : \mathbb{R}`.
* {forward (full := TauCeti.SeibergWitten.asdDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure)}`asdDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure`
  and
  {forward (full := TauCeti.SeibergWitten.complexDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure)}`complexDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure`:
  when the Kähler form is closed, a closed one-form $`a` with $`J_1 a` closed lies in the kernels of
  $`\delta_0` and $`\delta_{\omega}`.
* {forward}`TauCeti.SeibergWitten.complexDeformationOperator_eq_zero_of_inner_eq_eval₂`: for a
  metric $`g(u, w) = \sigma(u, J w)` with $`\sigma` closed, a closed one-form $`a` with $`J_1 a`
  closed lies in the kernel of $`\delta_{\omega}`.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2; reprinted in *Seiberg Witten and Gromov Invariants for
  Symplectic 4-Manifolds*, International Press, 2000.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* D. Salamon, _Spin Geometry and Seiberg–Witten Invariants_, Birkhäuser, 1999, §7.4, §12.1.
-/

public section

noncomputable section

open Bundle Module Real Set exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

section FibreEvaluation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise evaluation $`g \mapsto g(x)` of a smooth zero-form as a linear map. -/
private def zeroFormEval (x : M) : SmoothForm I M ℝ 0 →ₗ[ℝ] ℝ where
  toFun g := g.val x 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp]
private theorem zeroFormEval_apply (x : M) (g : SmoothForm I M ℝ 0) :
    zeroFormEval x g = g.val x 0 :=
  (rfl)

section TwoFormBivectorEval

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Fibrewise bivector evaluation
$`\eta \mapsto \operatorname{alternatingFormEquiv}(T_x M, 2)^{-1}(\eta_x)` of a smooth two-form as a
linear map. -/
private def twoFormBivectorEval (x : M) [FiniteDimensional ℝ (TangentSpace I x)] :
    SmoothForm I M ℝ 2 →ₗ[ℝ] ⋀[ℝ]^2 (TangentSpace I x) where
  toFun η := (alternatingFormEquiv (TangentSpace I x) 2).symm (η.val x)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp]
private theorem twoFormBivectorEval_apply (x : M) [FiniteDimensional ℝ (TangentSpace I x)]
    (η : SmoothForm I M ℝ 2) :
    twoFormBivectorEval x η = (alternatingFormEquiv (TangentSpace I x) 2).symm (η.val x) :=
  (rfl)

section TargetEval

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Fibrewise evaluation
$`(g, \eta) \mapsto (g(x), \operatorname{alternatingFormEquiv}(T_x M, 2)^{-1}(\eta_x))` on
$`\Omega^0(M) \times \Omega^+(M)`, bundled as a linear map. -/
def deformationTargetEval (o : Manifold.Orientation I M (Fin (2 + 2))) (x : M) :
    letI := o.fact_finrank_tangentSpace x
    haveI : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o →ₗ[ℝ]
      ℝ × ⋀[ℝ]^2 (TangentSpace I x) :=
  letI := o.fact_finrank_tangentSpace x
  haveI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  (zeroFormEval x).prodMap (twoFormBivectorEval x ∘ₗ (SmoothForm.selfDualForms o).subtype)

@[simp]
theorem deformationTargetEval_apply (o : Manifold.Orientation I M (Fin (2 + 2))) (x : M)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (letI := o.fact_finrank_tangentSpace x
     haveI : FiniteDimensional ℝ (TangentSpace I x) :=
       VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
     deformationTargetEval o x p) =
      (letI := o.fact_finrank_tangentSpace x
       haveI : FiniteDimensional ℝ (TangentSpace I x) :=
         VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
       (p.1.val x 0,
         (alternatingFormEquiv (TangentSpace I x) 2).symm ((p.2 : SmoothForm I M ℝ 2).val x))) :=
  (rfl)

/-- Fibrewise extensionality for elements of $`\Omega^0(M) \times \Omega^+(M)` read via
{name}`deformationTargetEval`. -/
theorem ext_deformationTarget (o : Manifold.Orientation I M (Fin (2 + 2)))
    {p q : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o}
    (h : ∀ x : M, deformationTargetEval o x p = deformationTargetEval o x q) :
    p = q := by
  refine Prod.ext (Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
    (Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_)
  · rw [Subsingleton.elim u 0]
    exact (Prod.mk.inj (h x)).1
  · let _ := o.fact_finrank_tangentSpace x
    have _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    exact (alternatingFormEquiv (TangentSpace I x) 2).symm.injective (Prod.mk.inj (h x)).2

end TargetEval

end TwoFormBivectorEval

end FibreEvaluation

/-! ### Target almost complex structure on $`\Omega^0(M) \times \Omega^+(M)` -/

section Target

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))

/-- The ambient smooth-form linear map underlying {forward}`deformationTargetComplexStructure` on
$`\Omega^0(M) \times \Omega^2(M)`. -/
private def deformationTargetAmbientMap (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) :
    SmoothForm I M ℝ 0 × SmoothForm I M ℝ 2 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm I M ℝ 2 :=
  ((-((√2 / 2 : ℝ) • SmoothForm.innerZeroForm (k := 2) (l := 2) o (J.kahlerTwoForm hJ))) ∘ₗ
      LinearMap.snd ℝ (SmoothForm I M ℝ 0) (SmoothForm I M ℝ 2)).prod
    (((√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJ)) ∘ₗ
        LinearMap.fst ℝ (SmoothForm I M ℝ 0) (SmoothForm I M ℝ 2) -
      ((2⁻¹ : ℝ) • J.toEndomorphism.realAlternatingDerivation (k := 2)) ∘ₗ
        LinearMap.snd ℝ (SmoothForm I M ℝ 0) (SmoothForm I M ℝ 2))

private theorem deformationTargetAmbientMap_fst (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (p : SmoothForm I M ℝ 0 × SmoothForm I M ℝ 2) :
    (deformationTargetAmbientMap o J hJ p).1 =
      -((√2 / 2 : ℝ) • SmoothForm.innerZeroForm (k := 2) (l := 2) o (J.kahlerTwoForm hJ) p.2) :=
  (rfl)

private theorem deformationTargetAmbientMap_snd (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (p : SmoothForm I M ℝ 0 × SmoothForm I M ℝ 2) :
    (deformationTargetAmbientMap o J hJ p).2 =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJ) p.1 -
        (2⁻¹ : ℝ) • J.toEndomorphism.realAlternatingDerivation p.2 :=
  (rfl)

private theorem deformationTargetAmbientMap_apply_eq {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (p : SmoothForm I M ℝ 0 × SmoothForm I M ℝ 2) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     ((deformationTargetAmbientMap o J hJ p).1.val x 0,
       (alternatingFormEquiv (TangentSpace I x) 2).symm
         ((deformationTargetAmbientMap o J hJ p).2.val x))) =
      (letI := o.fact_finrank_tangentSpace x
       deformationComplexStructure (J.almostComplexStructureAt x)
         (p.1.val x 0, (alternatingFormEquiv (TangentSpace I x) 2).symm (p.2.val x))) := by
  let _ := o.fact_finrank_tangentSpace x
  refine Prod.ext ?_ ?_
  · rw [← zeroFormEval_apply, deformationTargetAmbientMap_fst, map_neg, map_smul]
    simp [alternatingFormInner_apply]
  · have hsnd : (deformationTargetAmbientMap o J hJ p).2 =
        (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJ) p.1 +
          (2⁻¹ : ℝ) • (-J.toEndomorphism.realAlternatingDerivation p.2) := by
      rw [deformationTargetAmbientMap_snd, smul_neg, sub_eq_add_neg]
    rw [← twoFormBivectorEval_apply, hsnd, map_add, map_smul, map_smul,
      twoFormBivectorEval_apply, twoFormBivectorEval_apply,
      J.alternatingFormEquiv_symm_neg_realAlternatingDerivation_two hJ]
    simp [SmoothForm.wedge_zero_right_apply_eq_smul, smul_smul]

private theorem deformationTargetAmbientMap_snd_mem_selfDualForms
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (deformationTargetAmbientMap o J hJo.inner_apply_apply
      (p.1, (p.2 : SmoothForm I M ℝ 2))).2 ∈
      SmoothForm.selfDualForms (I := I) (M := M) o := by
  rw [SmoothForm.mem_selfDualForms]
  apply Subtype.ext
  funext x
  let _ := o.fact_finrank_tangentSpace x
  have hkl : 2 + 2 = finrank ℝ (TangentSpace I x) := (o.fact_finrank_tangentSpace x).out.symm
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  have hp := SmoothForm.hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms o p.2.property x
  have hfib := (Prod.mk.inj (deformationTargetAmbientMap_apply_eq o hJo.inner_apply_apply
    (p.1, (p.2 : SmoothForm I M ℝ 2)) x)).2
  have hsd := hodgeStar_deformationComplexStructure_snd hkl he h₀ h₂
    (p := (p.1.val x 0,
      (alternatingFormEquiv (TangentSpace I x) 2).symm
        ((p.2 : SmoothForm I M ℝ 2).val x))) hp
  set η := (deformationTargetAmbientMap o J hJo.inner_apply_apply
    (p.1, (p.2 : SmoothForm I M ℝ 2))).2
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply]
  apply (alternatingFormEquiv (TangentSpace I x) 2).symm.injective
  have hstar : (alternatingFormEquiv (TangentSpace I x) 2).symm
      ((o.orientationAt x).formHodgeStar hkl (η.val x)) =
      (o.orientationAt x).hodgeStar hkl
        ((alternatingFormEquiv (TangentSpace I x) 2).symm (η.val x)) := by
    apply (alternatingFormEquiv (TangentSpace I x) 2).injective
    rw [LinearEquiv.apply_symm_apply,
      ← (o.orientationAt x).formHodgeStar_alternatingFormEquiv,
      LinearEquiv.apply_symm_apply]
  rw [hstar, hfib]
  exact hsd

private def deformationTargetLinearMap (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) :
    Module.End ℝ (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :=
  let embed : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm I M ℝ 2 :=
    (LinearMap.fst ℝ _ _).prod
      ((SmoothForm.selfDualForms (I := I) (M := M) o).subtype.comp (LinearMap.snd ℝ _ _))
  let F := deformationTargetAmbientMap o J hJo.inner_apply_apply ∘ₗ embed
  (LinearMap.fst ℝ _ _ ∘ₗ F).prod <|
    (LinearMap.snd ℝ _ _ ∘ₗ F).codRestrict _
      (deformationTargetAmbientMap_snd_mem_selfDualForms o J hJo)

private theorem deformationTargetLinearMap_apply_eq (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
    deformationTargetEval o x (deformationTargetLinearMap o J hJo p) =
      (letI := o.fact_finrank_tangentSpace x
       deformationComplexStructure (J.almostComplexStructureAt x) (deformationTargetEval o x p)) :=
  deformationTargetAmbientMap_apply_eq o hJo.inner_apply_apply (p.1, (p.2 : SmoothForm I M ℝ 2)) x

private theorem deformationTargetLinearMap_comp_self (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) :
    deformationTargetLinearMap o J hJo ∘ₗ deformationTargetLinearMap o J hJo = -LinearMap.id := by
  refine LinearMap.ext fun p ↦ ext_deformationTarget o fun x ↦ ?_
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, map_neg,
    deformationTargetLinearMap_apply_eq, deformationTargetLinearMap_apply_eq,
    deformationComplexStructure_deformationComplexStructure
      (o.fact_finrank_tangentSpace x).out.symm he h₀ h₂
      (SmoothForm.hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms o p.2.property x)]

/-- *The global almost complex structure $`J'` on $`\Omega^0(M) \times \Omega^+(M)`* induced by a
metric- and orientation-compatible smooth almost complex structure {lean}`J` on $`(M, g, o)`. At
every point $`x : M`, it acts on $`(g(x), \eta_x)` as {name}`deformationSelfDualComplexStructure` on
$`\mathbb{R} \times \Lambda^+_x`. -/
def deformationTargetComplexStructure (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) :
    AlmostComplexStructure
      (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) where
  toLinearMap := deformationTargetLinearMap o J hJo
  square_neg := deformationTargetLinearMap_comp_self o J hJo

/-- The zero-form component of $`J'(g, \eta)` is $`-(\sqrt{2} / 2) \langle\omega, \eta\rangle`,
where $`\omega =` {lean}`J.kahlerTwoForm` and
$`\langle\omega, \eta\rangle = \operatorname{innerZeroForm}(o, \omega, \eta)`. -/
@[simp]
theorem deformationTargetComplexStructure_apply_fst (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (deformationTargetComplexStructure o J hJo p).1 =
      -((√2 / 2 : ℝ) • SmoothForm.innerZeroForm (k := 2) (l := 2) o
        (J.kahlerTwoForm hJo.inner_apply_apply) (p.2 : SmoothForm I M ℝ 2)) :=
  (rfl)

/-- The self-dual two-form component of $`J'(g, \eta)` is
$`(\sqrt{2} / 2) (\omega \land g) - (1 / 2) D_J \eta`, where $`\omega =` {lean}`J.kahlerTwoForm` and
$`D_J =` {lean}`J.toEndomorphism.realAlternatingDerivation`. -/
@[simp]
theorem coe_deformationTargetComplexStructure_apply_snd (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    ((deformationTargetComplexStructure o J hJo p).2 : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) p.1 -
        (2⁻¹ : ℝ) • J.toEndomorphism.realAlternatingDerivation (p.2 : SmoothForm I M ℝ 2) :=
  (rfl)

/-- *Fibrewise formula for {name}`deformationTargetComplexStructure`:* at every point $`x : M`,
{lean}`deformationTargetComplexStructure o J hJo` acts as
{name}`deformationComplexStructure` applied to {lean}`J.almostComplexStructureAt x`. -/
theorem deformationTargetComplexStructure_apply_eq (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     ((deformationTargetComplexStructure o J hJo p).1.val x 0,
       (alternatingFormEquiv (TangentSpace I x) 2).symm
         (((deformationTargetComplexStructure o J hJo p).2 : SmoothForm I M ℝ 2).val x))) =
      (letI := o.fact_finrank_tangentSpace x
       deformationComplexStructure (J.almostComplexStructureAt x)
         (p.1.val x 0,
           (alternatingFormEquiv (TangentSpace I x) 2).symm ((p.2 : SmoothForm I M ℝ 2).val x))) :=
  deformationTargetLinearMap_apply_eq o J hJo p x

private theorem deformationTargetEval_complexStructure (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
    deformationTargetEval o x (deformationTargetComplexStructure o J hJo p) =
      (letI := o.fact_finrank_tangentSpace x
       deformationComplexStructure (J.almostComplexStructureAt x) (deformationTargetEval o x p)) :=
  deformationTargetComplexStructure_apply_eq o J hJo p x

/-- *Pointwise orthogonality of {name}`deformationTargetComplexStructure`:* at every point $`x : M`,
$`J'` preserves the pointwise inner product
$`(p, q) \mapsto p_1(x)\, q_1(x) + \langle p_2(x), q_2(x)\rangle` on
$`\Omega^0(M) \times \Omega^+(M)`. -/
theorem inner_deformationTargetComplexStructure (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o)
    (p q : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
    (deformationTargetComplexStructure o J hJo p).1.val x 0 *
        (deformationTargetComplexStructure o J hJo q).1.val x 0 +
      alternatingFormInner (TangentSpace I x) 2
        (((deformationTargetComplexStructure o J hJo p).2 : SmoothForm I M ℝ 2).val x)
        (((deformationTargetComplexStructure o J hJo q).2 : SmoothForm I M ℝ 2).val x) =
      p.1.val x 0 * q.1.val x 0 +
        alternatingFormInner (TangentSpace I x) 2
          ((p.2 : SmoothForm I M ℝ 2).val x) ((q.2 : SmoothForm I M ℝ 2).val x) := by
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  have hfp := deformationTargetComplexStructure_apply_eq o J hJo p x
  have hfq := deformationTargetComplexStructure_apply_eq o J hJo q x
  rw [alternatingFormInner_apply, alternatingFormInner_apply,
    (Prod.mk.inj hfp).1, (Prod.mk.inj hfp).2, (Prod.mk.inj hfq).1, (Prod.mk.inj hfq).2]
  exact inner_deformationComplexStructure (o.fact_finrank_tangentSpace x).out.symm he h₀ h₂
    (SmoothForm.hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms o p.2.property x)

/-- *The pointwise skew-adjointness of $`J'`:* at every point $`x : M`,
$`\langle J' p, q\rangle_x = -\langle p, J' q\rangle_x` for the pointwise inner product
$`(p, q) \mapsto p_1(x)\, q_1(x) + \langle p_2(x), q_2(x)\rangle` on
$`\Omega^0(M) \times \Omega^+(M)`. -/
theorem inner_deformationTargetComplexStructure_left (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o)
    (p q : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
    (deformationTargetComplexStructure o J hJo p).1.val x 0 * q.1.val x 0 +
      alternatingFormInner (TangentSpace I x) 2
        (((deformationTargetComplexStructure o J hJo p).2 : SmoothForm I M ℝ 2).val x)
        ((q.2 : SmoothForm I M ℝ 2).val x) =
      -(p.1.val x 0 * (deformationTargetComplexStructure o J hJo q).1.val x 0 +
        alternatingFormInner (TangentSpace I x) 2 ((p.2 : SmoothForm I M ℝ 2).val x)
          (((deformationTargetComplexStructure o J hJo q).2 : SmoothForm I M ℝ 2).val x)) := by
  have h := inner_deformationTargetComplexStructure o J hJo p
    (deformationTargetComplexStructure o J hJo q) x
  rw [AlmostComplexStructure.apply_apply] at h
  simp only [Prod.fst_neg, Prod.snd_neg, Submodule.coe_neg, Pi.neg_apply,
    neg_apply, LinearMap.map_neg, mul_neg] at h
  linarith

/-- {lean}`deformationTargetComplexStructure o J hJo` commutes with right multiplication by smooth
functions ($`C^{\infty}(M)`-linearity). -/
theorem deformationTargetComplexStructure_mulRight (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) (f : SmoothForm I M ℝ 0)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    deformationTargetComplexStructure o J hJo (deformationTargetMulRight o f p) =
      deformationTargetMulRight o f (deformationTargetComplexStructure o J hJo p) := by
  have hmulfib (r : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
      deformationTargetEval o x (deformationTargetMulRight o f r) =
        f.val x 0 • deformationTargetEval o x r := by
    let _ := o.fact_finrank_tangentSpace x
    refine Prod.ext ?_ ?_
    · simp [SmoothForm.wedge_apply_zero_right, mul_comm]
    · simp [SmoothForm.wedge_zero_right_apply_eq_smul]
  refine ext_deformationTarget o fun x ↦ ?_
  let _ := o.fact_finrank_tangentSpace x
  rw [deformationTargetEval_complexStructure, hmulfib, map_smul, hmulfib,
    deformationTargetEval_complexStructure]

end Target

/-! ### Taubes's complex-linear operator $`\delta_{\omega}` and the principal-symbol homotopy -/

section ComplexOperator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- *Taubes's complex-linear Seiberg–Witten deformation operator*
$`\delta_{\omega} = \operatorname{complexLinearPart}(J_1, J', \delta_0) = (\delta_0 - J' \circ \delta_0 \circ J_1) / 2`,
acting from smooth one-forms to $`\Omega^0(M) \times \Omega^+(M)` on an oriented Riemannian
four-manifold with a compatible almost complex structure {lean}`J`. -/
def complexDeformationOperator (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o :=
  TauCeti.complexLinearPart J.covectorComplexStructure.toLinearMap
    (deformationTargetComplexStructure o J hJo).toLinearMap (asdDeformationOperator o)

/-- Unfolding {name}`complexDeformationOperator` as
$`2^{-1} \cdot (\delta_0 a - J'(\delta_0(J_1 a)))`. -/
theorem complexDeformationOperator_apply (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o)
    (a : SmoothForm I M ℝ 1) :
    complexDeformationOperator o J hJo a =
      (2⁻¹ : ℝ) • (asdDeformationOperator o a -
        deformationTargetComplexStructure o J hJo
          (asdDeformationOperator o (J.covectorComplexStructure a))) :=
  TauCeti.complexLinearPart_apply _ _ _ a

/-- *$`\delta_{\omega}` is complex linear* with respect to {lean}`J.covectorComplexStructure` on
$`\Omega^1(M)` and {lean}`deformationTargetComplexStructure o J hJo` on
$`\Omega^0(M) \times \Omega^+(M)`. -/
theorem isComplexLinearMap_complexDeformationOperator (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o) :
    IsComplexLinearMap J.covectorComplexStructure (deformationTargetComplexStructure o J hJo)
      (complexDeformationOperator o J hJo) :=
  (isComplexLinearMap_iff_isComplexLinear _ _ _).mpr <|
    TauCeti.isComplexLinear_complexLinearPart J.covectorComplexStructure.square_neg
      (deformationTargetComplexStructure o J hJo).square_neg (asdDeformationOperator o)

/-- The difference $`\delta_{\omega} - \delta_0` is minus the $`(J_1, J')`-complex-antilinear part
of $`\delta_0`. -/
theorem complexDeformationOperator_sub_asdDeformationOperator_eq_neg_complexAntilinearPart
    (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) :
    complexDeformationOperator o J hJo - asdDeformationOperator o =
      -TauCeti.complexAntilinearPart J.covectorComplexStructure.toLinearMap
        (deformationTargetComplexStructure o J hJo).toLinearMap (asdDeformationOperator o) := by
  have key {x y z : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o}
      (h : x + y = z) : x - z = -y := by
    subst h
    abel
  exact key (TauCeti.complexLinearPart_add_complexAntilinearPart
    J.covectorComplexStructure.toLinearMap
    (deformationTargetComplexStructure o J hJo).toLinearMap (asdDeformationOperator o))

private theorem complexDeformationOperator_commutator_eq_two_inv_smul
    (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) (a : SmoothForm I M ℝ 1) (f : SmoothForm I M ℝ 0) :
    complexDeformationOperator o J hJo (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (complexDeformationOperator o J hJo a) =
      (2⁻¹ : ℝ) •
        ((asdDeformationOperator o (SmoothForm.wedge a f) -
            deformationTargetMulRight o f (asdDeformationOperator o a)) -
          deformationTargetComplexStructure o J hJo
            (asdDeformationOperator o (SmoothForm.wedge (J.covectorComplexStructure a) f) -
              deformationTargetMulRight o f
                (asdDeformationOperator o (J.covectorComplexStructure a)))) := by
  have hsmul_sub (x y : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
      (2⁻¹ : ℝ) • x - (2⁻¹ : ℝ) • y = (2⁻¹ : ℝ) • (x - y) :=
    (@smul_sub ℝ _ _ Module.toDistribMulAction.toDistribSMul (2⁻¹ : ℝ) x y).symm
  rw [complexDeformationOperator_apply, complexDeformationOperator_apply,
    J.covectorComplexStructure_wedge_zero_right, map_smul, map_sub,
    ← deformationTargetComplexStructure_mulRight, hsmul_sub,
    map_sub (deformationTargetComplexStructure o J hJo).toLinearMap]
  congr 1
  abel

/-- *$`\delta_{\omega}` and $`\delta_0` have the exact same commutator with multiplication by smooth
functions:*
$`\delta_{\omega}(a \land f) - \delta_{\omega}(a) \land f = \delta_0(a \land f) - \delta_0(a) \land f`.
-/
theorem complexDeformationOperator_commutator_eq (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o)
    (a : SmoothForm I M ℝ 1) (f : SmoothForm I M ℝ 0) :
    complexDeformationOperator o J hJo (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (complexDeformationOperator o J hJo a) =
      asdDeformationOperator o (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (asdDeformationOperator o a) := by
  rw [complexDeformationOperator_commutator_eq_two_inv_smul]
  refine ext_deformationTarget o fun x ↦ ?_
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  have hCa : deformationTargetEval o x
      (asdDeformationOperator o (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (asdDeformationOperator o a)) = _ :=
    asdDeformationOperator_commutator_eq_deformationSymbol o a f x
  have hCJa : deformationTargetEval o x
      (asdDeformationOperator o (SmoothForm.wedge (J.covectorComplexStructure a) f) -
        deformationTargetMulRight o f
          (asdDeformationOperator o (J.covectorComplexStructure a))) = _ :=
    asdDeformationOperator_commutator_eq_deformationSymbol o
      (J.covectorComplexStructure a) f x
  rw [J.rieszDual_covectorComplexStructure hJo.inner_apply_apply a x,
    ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hCJa
  rw [map_smul, map_sub, deformationTargetEval_complexStructure, hCa, hCJa]
  exact two_inv_smul_sub_deformationComplexStructure_deformationSymbol
    (o.fact_finrank_tangentSpace x).out.symm he h₀ h₂
    (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 f) x))
    (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv a x))

/-- *$`\delta_{\omega} - \delta_0` is $`C^{\infty}(M)`-linear (an operator of order zero):* it
commutes with right multiplication by any smooth function $`f \in \Omega^0(M)`. -/
theorem complexDeformationOperator_sub_asdDeformationOperator_wedge
    (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) (a : SmoothForm I M ℝ 1) (f : SmoothForm I M ℝ 0) :
    (complexDeformationOperator o J hJo - asdDeformationOperator o) (SmoothForm.wedge a f) =
      deformationTargetMulRight o f
        ((complexDeformationOperator o J hJo - asdDeformationOperator o) a) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact complexDeformationOperator_commutator_eq o J hJo a f

/-- *The linear deformation homotopy* $`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`
($`t \in \mathbb{R}`) interpolating between the real Atiyah–Hitchin–Singer operator $`\delta_0`
($`t = 0`) and Taubes's complex-linear operator $`\delta_{\omega}` ($`t = 1`). -/
def deformationHomotopy (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o) (t : ℝ) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o :=
  (1 - t) • asdDeformationOperator o + t • complexDeformationOperator o J hJo

@[simp]
theorem deformationHomotopy_zero (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o) :
    deformationHomotopy o J hJo 0 = asdDeformationOperator o := by
  simp [deformationHomotopy]

@[simp]
theorem deformationHomotopy_one (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o) :
    deformationHomotopy o J hJo 1 = complexDeformationOperator o J hJo := by
  simp [deformationHomotopy]

/-- $`\delta_t = \delta_0 + t (\delta_{\omega} - \delta_0)`: the homotopy perturbs $`\delta_0` by
{lean}`t` times the order-zero operator $`\delta_{\omega} - \delta_0`. -/
theorem deformationHomotopy_eq_add_smul_sub (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o) (t : ℝ) :
    deformationHomotopy o J hJo t =
      asdDeformationOperator o +
        t • (complexDeformationOperator o J hJo - asdDeformationOperator o) := by
  rw [deformationHomotopy]
  module

/-- *Invariance of the principal symbol along {name}`deformationHomotopy`:* for every
$`t : \mathbb{R}`, $`[\delta_t, \cdot \land f] = [\delta_0, \cdot \land f]`. -/
theorem deformationHomotopy_commutator_eq (o : Manifold.Orientation I M (Fin (2 + 2)))
    (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o) (t : ℝ)
    (a : SmoothForm I M ℝ 1) (f : SmoothForm I M ℝ 0) :
    deformationHomotopy o J hJo t (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (deformationHomotopy o J hJo t a) =
      asdDeformationOperator o (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (asdDeformationOperator o a) := by
  rw [deformationHomotopy_eq_add_smul_sub, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    complexDeformationOperator_sub_asdDeformationOperator_wedge, map_add, map_smul]
  module

/-- *Every operator $`\delta_t` along the homotopy has the elliptic principal symbol
{name}`deformationSymbol`:* at every $`x : M` and for every $`t : \mathbb{R}`,
$`\delta_t(a \land f) - \delta_t(a) \land f` evaluates at {lean}`x` to
$`\operatorname{deformationSymbol}(\operatorname{orientationAt}(o, x), \_, (df_x)^\sharp, (a_x)^\sharp)`,
which is bijective onto $`\mathbb{R} \times \Lambda^+_x` whenever $`(df)_x \ne 0`
({name}`TauCeti.SeibergWitten.deformationSymbolSelfDual_bijective`). -/
theorem deformationHomotopy_commutator_eq_deformationSymbol
    (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
    (hJo : J.IsCompatibleOrientation o) (t : ℝ) (a : SmoothForm I M ℝ 1)
    (f : SmoothForm I M ℝ 0) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     (((deformationHomotopy o J hJo t (SmoothForm.wedge a f) -
          deformationTargetMulRight o f (deformationHomotopy o J hJo t a)).1).val x 0,
       (alternatingFormEquiv (TangentSpace I x) 2).symm
         (((deformationHomotopy o J hJo t (SmoothForm.wedge a f) -
            deformationTargetMulRight o f
              (deformationHomotopy o J hJo t a)).2 : SmoothForm I M ℝ 2).val x))) =
      (letI := o.fact_finrank_tangentSpace x
       deformationSymbol (o.orientationAt x) (o.fact_finrank_tangentSpace x).out.symm
         (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 f) x))
         (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv a x))) := by
  rw [deformationHomotopy_commutator_eq]
  exact asdDeformationOperator_commutator_eq_deformationSymbol o a f x

/-! ### Closed one-forms with closed $`J`-rotation -/

/-- *Closed one-forms with closed {lean}`J`-rotation lie in $`\ker \delta_0`*: on an oriented
Riemannian four-manifold with a compatible almost complex structure {lean}`J` whose Kähler form is
closed, a closed smooth one-form {lean}`a` with $`J_1 a` closed is also coclosed (
{name (full := TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.codifferential_eq_zero_of_mextDeriv_covectorComplexStructure_eq_zero)}`codifferential_eq_zero_of_mextDeriv_covectorComplexStructure_eq_zero`),
so $`\delta_0 a = 0`. -/
theorem asdDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure
    {o : Manifold.Orientation I M (Fin (2 + 2))} {J : SmoothAlmostComplexStructure I M}
    (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) {a : SmoothForm I M ℝ 1}
    (ha : mextDerivₗ I 1 a = 0) (hJa : mextDerivₗ I 1 (J.covectorComplexStructure a) = 0) :
    asdDeformationOperator o a = 0 := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [asdDeformationOperator_apply_fst,
      hJo.codifferential_eq_zero_of_mextDeriv_covectorComplexStructure_eq_zero hω hJa, neg_zero,
      Prod.fst_zero]
  · rw [coe_asdDeformationOperator_apply_snd, ha, _root_.map_zero, smul_zero, Prod.snd_zero,
      ZeroMemClass.coe_zero]

/-- *Closed one-forms with closed {lean}`J`-rotation lie in $`\ker \delta_{\omega}`*: on an oriented
Riemannian four-manifold with a compatible almost complex structure {lean}`J` whose Kähler form is
closed, a closed smooth one-form {lean}`a` with $`J_1 a` closed satisfies $`\delta_{\omega} a = 0`,
since both {lean}`a` and $`J_1 a` lie in $`\ker \delta_0`. So {lean}`a` and $`J_1 a` span a complex
line in the kernel of Taubes's complex-linear operator. -/
theorem
    complexDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure
    {o : Manifold.Orientation I M (Fin (2 + 2))} {J : SmoothAlmostComplexStructure I M}
    (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) {a : SmoothForm I M ℝ 1}
    (ha : mextDerivₗ I 1 a = 0) (hJa : mextDerivₗ I 1 (J.covectorComplexStructure a) = 0) :
    complexDeformationOperator o J hJo a = 0 := by
  have hJJa : mextDerivₗ I 1 (J.covectorComplexStructure (J.covectorComplexStructure a)) = 0 := by
    rw [AlmostComplexStructure.apply_apply, map_neg, ha, neg_zero]
  rw [complexDeformationOperator_apply,
    asdDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure
      hJo hω ha hJa,
    asdDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure
      hJo hω hJa hJJa,
    _root_.map_zero, sub_zero, smul_zero]

/-- *Closed one-forms with closed {lean}`J`-rotation lie in $`\ker \delta_{\omega}` for the metric
of a closed compatible form.* Let the metric of an oriented four-manifold be
$`g(u, w) = \sigma(u, J w)` for a closed two-form {lean}`σ`, with {lean}`J` compatible with the
metric and the orientation. Then the Kähler form of {lean}`J` is {lean}`σ`, and a closed one-form
{lean}`a` whose rotation $`J_1 a` is closed satisfies $`\delta_{\omega} a = 0`. -/
theorem complexDeformationOperator_eq_zero_of_inner_eq_eval₂
    {o : Manifold.Orientation I M (Fin (2 + 2))} {J : SmoothAlmostComplexStructure I M}
    (hJo : J.IsCompatibleOrientation o) {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    (hg : ∀ x u w, ⟪u, w⟫ = σ.eval₂ x u (J x w)) {a : SmoothForm I M ℝ 1}
    (ha : mextDerivₗ I 1 a = 0) (hJa : mextDerivₗ I 1 (J.covectorComplexStructure a) = 0) :
    complexDeformationOperator o J hJo a = 0 := by
  refine
    complexDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure
      hJo ?_ ha hJa
  rw [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hg]
  exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).1 hσ

end ComplexOperator

end TauCeti.SeibergWitten
