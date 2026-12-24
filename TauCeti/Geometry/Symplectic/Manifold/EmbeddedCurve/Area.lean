/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Geometry.Symplectic.Manifold.ComassBound
public import TauCeti.Geometry.Symplectic.Manifold.CurvePairing
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic area of embedded pseudoholomorphic curves

Let $`X` be a manifold with a smooth almost complex structure $`J`, tamed by a closed two-form
$`\sigma`: $`\sigma(v, J v) > 0` for every nonzero tangent vector $`v`. Taubes's count of embedded
$`J`-holomorphic curves runs over the configurations of {name}`TauCeti.embeddedCurveConfigurations`,
whose components are the images of embedded pseudoholomorphic curves $`u : \Sigma \to X`, with
classes $`u_*[\Sigma] \in H_2(X; \mathbb{Z})` for the complex orientation of $`\Sigma`
({name}`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass`). The abstract weighted counts
({name}`TauCeti.configurationCount`) satisfy $`\operatorname{Gr}(0) = 1` and vanish in nonzero
torsion classes as soon as the classes of all candidates have positive area for one additive area
function. This file supplies that area for the actual embedded curves.

* *Regularity.* The parametrization of an embedded pseudoholomorphic curve is only assumed to be
  a $`C^1` immersion; by elliptic regularity it is smooth
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.contMDiff`), so it is a smooth embedding
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.toSmoothEmbedding`).
* *The area integral is positive.* Since the frames $`(e, i e)` of $`\Sigma` are positive for its
  complex orientation, and $`u^* \sigma(e, i e) = \sigma(du\, e, J\, du\, e) > 0` because $`u` is a
  $`J`-holomorphic immersion, the integral $`\int_\Sigma u^* \sigma` over the complex-oriented
  surface is positive
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.integralTopForm_mpullback_pos`). Here $`\sigma`
  need not be closed.
* *Periods are minus integrals.* The area of the curve class for a closed two-form $`\beta` is
  $`\int_\Sigma u^* \beta`
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.areaHom_homologyClass`). Its period, read with
  integer chain coefficients ({name}`TauCeti.uliftIntHomologyIso`), is
  $`\langle[\beta], u_*[\Sigma]\rangle = -\int_\Sigma u^* \beta`
  ({name}`TauCeti.EmbeddedPseudoholomorphicCurve`'s
  {forward (full := TauCeti.EmbeddedPseudoholomorphicCurve.closedFormHomologyPeriod_homologyClass_eq_neg_integralTopForm)}`closedFormHomologyPeriod_homologyClass_eq_neg_integralTopForm`).
  The sign is that of
  {name}`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`,
  which compares fundamental classes of homological orientations with integration.
* *Classes of embedded curves are curve classes, after that sign.* The class $`-u_*[\Sigma]` is a
  curve class of $`J` ({name}`TauCeti.SmoothAlmostComplexStructure.IsCurveClass`) for every embedded
  curve ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.isCurveClass_neg_homologyClass`).
* *Classes of embedded curves have negative period.* Hence $`\langle[\sigma], [C]\rangle < 0` for
  every embedded pseudoholomorphic image $`C`
  ({forward}`TauCeti.closedFormHomologyPeriod_embeddedCurveClass_neg`).

With the additive area $`A \mapsto -\langle[\sigma], A\rangle`
({forward}`TauCeti.exists_addMonoidHom_forall_pos_embeddedCurveClass`), the general statements about
configurations of candidates of positive area apply to embedded curves, for every compatibility
relation and every set of candidate embedded images:

* the only configuration in class $`0` is the empty one
  ({forward}`TauCeti.compatibleConfigurations_embeddedCurveClass_zero`,
  {forward}`TauCeti.embeddedCurveConfigurations_zero`), so the weighted count in class $`0` is $`1`
  ({forward}`TauCeti.configurationCount_embeddedCurveClass_zero`), whatever the weights;
* a nonzero class on which $`\sigma` has period zero, in particular a nonzero torsion class, has no
  configuration at all
  ({forward}`TauCeti.embeddedCurveConfigurations_eq_empty_of_closedFormHomologyPeriod_eq_zero`,
  {forward}`TauCeti.compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder`,
  {forward}`TauCeti.embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder`), so its count vanishes
  ({forward}`TauCeti.configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder`). A torsion
  class is not identified with the zero class here: its real periods vanish, but the empty
  configuration lies only in class $`0`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893, §1 and §2.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 2.2 (the energy of a closed curve is its symplectic
  area).
-/

public section

noncomputable section

open Set Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}

namespace EmbeddedPseudoholomorphicCurve

variable (C : EmbeddedPseudoholomorphicCurve J)

/-- *Embedded pseudoholomorphic curves are smooth.* The parametrization of an embedded
pseudoholomorphic curve, a $`C^1` immersion which is holomorphic for the smooth almost complex
structure {lean}`J`, is smooth, by elliptic regularity. -/
theorem contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ∞ C.toFun :=
  C.isPseudoholomorphic.contMDiff C.isImmersion.contMDiff

section SmoothEmbedding

variable [T2Space X]

/-- *An embedded pseudoholomorphic curve is a smooth embedding.* Its parametrization, a $`C^1`
embedding which is smooth by elliptic regularity, as a smooth embedding of the underlying real
surface. -/
def toSmoothEmbedding : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ C.carrier X where
  toContMDiffMap := ⟨C.toFun, C.contMDiff⟩
  isSmoothEmbedding_toFun :=
    -- The parametrizing Riemann surface, as a real smooth surface.
    haveI := IsManifold.restrictScalars ℝ C.isManifold
    ⟨C.contMDiff.isImmersion_of_injective_mfderiv (by simp)
      (C.isImmersion.mfderiv_injective one_ne_zero), C.isSmoothEmbedding.isEmbedding⟩

@[simp]
theorem coe_toSmoothEmbedding : ⇑C.toSmoothEmbedding = C.toFun := (rfl)

/-- The smooth embedding of an embedded pseudoholomorphic curve is pseudoholomorphic for the
complex structure of its Riemann surface. -/
theorem isPseudoholomorphic_toSmoothEmbedding :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ C.carrier) J
      C.toSmoothEmbedding :=
  C.isPseudoholomorphic

end SmoothEmbedding

/-- *The area integral of an embedded curve is positive.* If the two-form {lean}`σ` tames {lean}`J`,
the integral $`\int_\Sigma u^* \sigma` of its pullback along an embedded pseudoholomorphic curve
$`u : \Sigma \to X`, over $`\Sigma` with its complex orientation, is positive. -/
theorem integralTopForm_mpullback_pos {σ : SmoothTwoForm I X} (hσ : SmoothTwoForm.Tames σ J) :
    0 < integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (mpullback 𝓘(ℝ, ℂ) I C.toFun σ.val) := by
  have ho := orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold (N := C.carrier)
    ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)
  have hhol := isPseudoholomorphic_iff.1 C.isPseudoholomorphic
  rw [← SmoothForm.coe_mpullback C.toFun C.contMDiff]
  refine (integralTopForm_mpullback_nonneg C.contMDiff ho hhol fun c v ↦
    SmoothTwoForm.Tames.eval₂_nonneg hσ _ _).lt_of_ne fun h ↦ ?_
  -- A vanishing integral would force the differential to vanish, but `u` is an immersion.
  obtain ⟨c⟩ := (inferInstance : Nonempty C.carrier)
  have h0 := mfderiv_eq_zero_of_integralTopForm_mpullback_eq_zero C.contMDiff ho hhol
    (fun c v hv ↦ SmoothTwoForm.tames_iff.1 hσ _ v hv) h.symm c
  exact C.mfderiv_ne_zero c h0

variable [T2Space X] [SigmaCompactSpace X]

/-- The area of an embedded curve class is the integral of the pulled-back form over the
parametrizing surface with its complex orientation. -/
theorem areaHom_homologyClass (β : closedForms I X 2) :
    areaHom β C.homologyClass =
      integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) I C.toFun β.val.val) := by
  have hc : C.toContinuousMap = ⟨C.toFun, C.contMDiff.continuous⟩ := by
    ext; simp
  rw [homologyClass_def, complexHomologicalOrientation_def, hc]
  exact areaHom_mapFundamentalClass Complex.finrank_real_complex _ C.contMDiff β

/-- *Periods on the class of an embedded curve are minus integrals.* For every embedded
pseudoholomorphic curve $`u : \Sigma \to X` and every closed two-form {lean}`β` on {lean}`X`, the
period of {lean}`β` on the class $`u_*[\Sigma]`, read with integer chain coefficients, is
$`-\int_\Sigma u^* \beta` over $`\Sigma` with its complex orientation. -/
theorem closedFormHomologyPeriod_homologyClass_eq_neg_integralTopForm
    (β : closedForms I X 2) :
    closedFormHomologyPeriod β ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) =
      -integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) I C.toFun β.val.val) := by
  rw [← neg_eq_iff_eq_neg, ← areaHom_apply, areaHom_homologyClass]

/-- *Embedded curve classes are curve classes, after one sign.* For every embedded pseudoholomorphic
curve {lean}`C`, minus its class $`[C]`, read with integer coefficients, is a curve class of
{lean}`J`: the image of an integral fundamental class under a nonconstant {lean}`J`-holomorphic map,
on which periods of closed two-forms are integrals. -/
theorem isCurveClass_neg_homologyClass :
    J.IsCurveClass 𝓘(ℝ, ℂ) (-(uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) := by
  -- An injective map out of a Riemann surface, which has two points, is not constant.
  have hnc : ∃ c c', C.toFun c ≠ C.toFun c' := by
    have := ChartedSpace.perfectSpace (H := ℂ) (X := C.carrier)
    have := PerfectSpace.nontrivial C.carrier
    obtain ⟨c, c', hcc'⟩ := exists_pair_ne C.carrier
    exact ⟨c, c', C.injective.ne hcc'⟩
  have hu : C.toContinuousMap = ⟨C.toFun, C.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ by rw [coe_toContinuousMap, ContinuousMap.coe_mk]
  rw [homologyClass_def, hu]
  exact isCurveClass_neg_mapFundamentalClass C.contMDiff C.isPseudoholomorphic hnc

/-- *Embedded curves have negative period.* If the closed two-form {lean}`σ` tames {lean}`J`, then
$`\langle[\sigma], u_*[\Sigma]\rangle < 0` for every embedded pseudoholomorphic curve
$`u : \Sigma \to X`: it is minus the positive area $`\int_\Sigma u^* \sigma`. -/
theorem closedFormHomologyPeriod_homologyClass_neg {σ : closedForms I X 2}
    (hσ : SmoothTwoForm.Tames σ.val J) :
    closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) <
      0 := by
  rw [closedFormHomologyPeriod_homologyClass_eq_neg_integralTopForm, neg_neg_iff_pos]
  exact C.integralTopForm_mpullback_pos hσ

end EmbeddedPseudoholomorphicCurve

variable [T2Space X] [SigmaCompactSpace X] {σ : closedForms I X 2} {A : secondHomology X}
  {r : Set X → Set X → Prop} {s : Set (Set X)}

/-- *Embedded images have negative period.* If the closed two-form {lean}`σ` tames {lean}`J`, then
$`\langle[\sigma], [C]\rangle < 0` for every embedded pseudoholomorphic image $`C`. -/
theorem closedFormHomologyPeriod_embeddedCurveClass_neg (hσ : SmoothTwoForm.Tames σ.val J)
    {S : Set X} (hS : IsEmbeddedPseudoholomorphicImage J S) :
    closedFormHomologyPeriod σ
      ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) < 0 := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  rw [embeddedCurveClass_range]
  exact C.closedFormHomologyPeriod_homologyClass_neg hσ

/-- *A positive area for the candidates of the count.* If a closed two-form {lean}`σ` tames
{lean}`J`, there is an additive map $`\operatorname{area} : H_2(X; \mathbb{Z}) \to \mathbb{R}`, a
signed symplectic area vanishing where the period of {lean}`σ` does, which is positive on the class
of every embedded pseudoholomorphic image. This is the positivity hypothesis of the area statements
about the weighted counts of configurations, such as {name}`TauCeti.configurationCount_zero`. -/
theorem exists_addMonoidHom_forall_pos_embeddedCurveClass (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ area : secondHomology X →+ ℝ,
      (∀ A : secondHomology X,
        closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) = 0 →
        area A = 0) ∧
      ∀ S : Set X, IsEmbeddedPseudoholomorphicImage J S → 0 < area (embeddedCurveClass J S) := by
  refine ⟨areaHom σ, fun A hA ↦ ?_, fun S hS ↦ ?_⟩
  · rw [areaHom_apply, hA, neg_zero]
  · rw [areaHom_apply, neg_pos]
    exact closedFormHomologyPeriod_embeddedCurveClass_neg hσ hS

/-- *The empty configuration is the only one in class zero.* If a closed two-form tames {lean}`J`, a
configuration of embedded pseudoholomorphic images, for any compatibility relation, in class $`0`
is empty. -/
theorem compatibleConfigurations_embeddedCurveClass_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S) :
    compatibleConfigurations r (embeddedCurveClass J) s 0 = {0} := by
  obtain ⟨area, -, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact compatibleConfigurations_zero fun S hS ↦ harea S (hs S hS)

/-- *Nonzero torsion classes carry no configuration.* If a closed two-form tames {lean}`J`, there is
no configuration of embedded pseudoholomorphic images, for any compatibility relation, in a
nonzero torsion class of $`H_2(X; \mathbb{Z})`. -/
theorem compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    compatibleConfigurations r (embeddedCurveClass J) s A = ∅ := by
  obtain ⟨area, -, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact compatibleConfigurations_eq_empty_of_area_nonpos (fun S hS ↦ harea S (hs S hS))
    (area.isOfFinAddOrder hA).eq_zero'.le hA₀

/-- *The only configuration in class zero is the empty one.* If a closed two-form tames {lean}`J`,
the empty configuration is the only configuration of embedded pseudoholomorphic curves in the
class $`0`. -/
theorem embeddedCurveConfigurations_zero (hσ : SmoothTwoForm.Tames σ.val J) :
    embeddedCurveConfigurations J 0 = {0} := by
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_embeddedCurveClass_zero hσ fun _ hS ↦ hS

/-- *Nonzero classes of zero area have no configurations.* If the closed two-form {lean}`σ` tames
{lean}`J` and has period zero on a nonzero class {lean}`A`, there is no configuration of embedded
pseudoholomorphic curves in class {lean}`A`. -/
theorem embeddedCurveConfigurations_eq_empty_of_closedFormHomologyPeriod_eq_zero
    (hσ : SmoothTwoForm.Tames σ.val J)
    (hA : closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) = 0)
    (hA₀ : A ≠ 0) : embeddedCurveConfigurations J A = ∅ := by
  obtain ⟨area, harea, hpos⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_eq_empty_of_area_nonpos
    (s := {S | IsEmbeddedPseudoholomorphicImage J S}) (fun S hS ↦ hpos S hS) (harea A hA).le hA₀

/-- *Nonzero torsion classes have no configurations.* If a closed two-form tames {lean}`J`, there is
no configuration of embedded pseudoholomorphic curves in a nonzero class of finite order. -/
theorem embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    embeddedCurveConfigurations J A = ∅ := by
  have h := (closedFormHomologyPeriod σ).isOfFinAddOrder
    ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom.isOfFinAddOrder hA) |>.eq_zero'
  rw [LinearMap.toAddMonoidHom_coe] at h
  exact embeddedCurveConfigurations_eq_empty_of_closedFormHomologyPeriod_eq_zero hσ h hA₀

section Count

variable {R : Type*} [CommSemiring R] {w : Set X → ℕ → R}

/-- *The count of embedded curves in class zero is $`1`.* If a closed two-form tames {lean}`J` and
the candidates are embedded pseudoholomorphic images, the weighted count of their configurations in
class $`0` is $`1`, the weight of the empty configuration, for any compatibility relation and any
weights. -/
theorem configurationCount_embeddedCurveClass_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S) :
    configurationCount r (embeddedCurveClass J) w s 0 = 1 := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact configurationCount_zero fun S hS ↦ hpos S (hs S hS)

/-- *The count of embedded curves vanishes in nonzero torsion classes.* If a closed two-form tames
{lean}`J` and the candidates are embedded pseudoholomorphic images, the weighted count of their
configurations in a nonzero class of finite order is $`0`. -/
theorem configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    configurationCount r (embeddedCurveClass J) w s A = 0 := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact configurationCount_eq_zero_of_isOfFinAddOrder (fun S hS ↦ hpos S (hs S hS)) hA hA₀

end Count

end TauCeti
