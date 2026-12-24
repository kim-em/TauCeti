/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import scripts.DocRoles

set_option doc.verso true

/-!
# Gauge transformations on the trivial principal bundle

On the trivial smooth principal $`G`-bundle {forward_lean}`Bundle.Trivial B G` over a manifold $`B`,
every smooth map $`O : B \to G` defines an element $`u(b, g) = g^{-1} O(b) g` of the gauge group
({forward}`TauCeti.PrincipalBundle.trivialGauge`), whose bundle automorphism is left multiplication
$`\Phi_u(b, g) = (b, O(b) g)` ({forward}`TauCeti.PrincipalBundle.gaugeMap_trivialGauge_homeomorph`).
Conversely, restricting any gauge transformation to $`\operatorname{unitSection}(B, G)` recovers the
map $`B \to G`, yielding a multiplicative equivalence
$`C^\infty_{IB, IG}(B, G) \simeq_{*} \operatorname{gaugeGroup}(G, \operatorname{Bundle.Trivial}(B, G), IB, IG)`
({forward}`TauCeti.PrincipalBundle.trivialGaugeEquiv`).

Under the inverse-pullback left action $`\omega \mapsto (\Phi_{u^{-1}})^* \omega` on
$`\omega = \operatorname{unitSectionConnectionForm}(IG, G, a)`, specializing the local-potential
transformation law
{name}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply` along
the unit section $`s_1` gives

$`s_1^* ((\Phi_{u^{-1}})^* \omega) = \operatorname{Ad}(O) a + (O^{-1})^* \theta`

({forward (full := TauCeti.PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply)}`mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`),
which for a matrix group is $`\operatorname{Ad}(O) a - (dO) O^{-1}`.

When $`EG` is finite-dimensional and both $`IB` and $`IG` are boundaryless, specializing
{name}`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_apply` to the
canonical Lie bracket {name}`GroupLieAlgebra.bracketCLM` applied to $`IG` and $`G` shows that the
local curvature transforms by $`\operatorname{Ad}(O)`
({forward (full := TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply)}`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`).

## Main definitions

* {forward}`TauCeti.PrincipalBundle.trivialGauge`: the gauge transformation
  $`u(b, g) = g^{-1} O(b) g` determined by a smooth map $`O : B \to G`.
* {forward}`TauCeti.PrincipalBundle.trivialGaugeEquiv`: the multiplicative equivalence
  $`C^\infty_{IB, IG}(B, G) \simeq_{*} \operatorname{gaugeGroup}(G, \operatorname{Bundle.Trivial}(B, G), IB, IG)`
  identifying gauge transformations with smooth $`G`-valued maps on $`B` via restriction to
  {name (full := TauCeti.ManifoldTotalSpace.unitSection)}`unitSection`.

## Main results

* {forward}`TauCeti.PrincipalBundle.gaugeMap_trivialGauge_homeomorph`:
  $`\Phi_u(b, g) = (b, O(b) g)`.
* {forward (full := TauCeti.PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply)}`mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`:
  the left gauge action of {forward}`TauCeti.PrincipalBundle.trivialGauge` applied to $`hO` sends
  the local potential $`a` to $`\operatorname{Ad}(O) a + (O^{-1})^* \theta` (specializing
  {name (full := TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply)}`IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply`).
* {forward (full := TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply)}`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`:
  for a finite-dimensional Lie algebra and boundaryless base and group models, the left gauge action
  of {forward}`TauCeti.PrincipalBundle.trivialGauge` applied to $`hO` sends the local curvature
  $`F_a` (computed with {name}`GroupLieAlgebra.bracketCLM` applied to $`IG` and $`G`) to
  $`\operatorname{Ad}(O) F_a` (specializing
  {name (full := TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_apply)}`IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_apply`).

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §1 and §5.
* D. S. Freed, _Classical Chern–Simons theory, Part 1_, Adv. Math. 113 (1995), §1.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace
  (contMDiff_trivialFiberCoord contMDiff_unitSection proj proj_homeomorph proj_smul
    trivialFiberCoord unitSection unitSection_def)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.PrincipalBundle

section Gauge

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup IG ∞ G]

/-- *The gauge transformation on {lean}`Bundle.Trivial B G` determined by a smooth map
$`O : B \to G`*: the equivariant map $`u(b, g) = g^{-1} O(b) g`, whose bundle automorphism is left
multiplication $`(b, g) \mapsto (b, O(b) g)`. -/
def trivialGauge {O : B → G} (hO : ContMDiff IB IG ∞ O) :
    gaugeGroup G (Bundle.Trivial B G) IB IG where
  val x := (trivialFiberCoord B G x)⁻¹ * O (proj G (Bundle.Trivial B G) x) *
    trivialFiberCoord B G x
  property := mem_gaugeGroup_iff.mpr <| by
    refine ⟨((contMDiff_trivialFiberCoord.inv.mul
      (hO.comp (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG))).mul
        contMDiff_trivialFiberCoord), fun g x ↦ ?_⟩
    simp only [trivialFiberCoord_op_smul, proj_smul]
    group

/-- The value of {lean}`trivialGauge hO` is the base gauge map conjugated by the fibre coordinate.
-/
theorem trivialGauge_apply {O : B → G} (hO : ContMDiff IB IG ∞ O)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    (trivialGauge hO).val x =
      (trivialFiberCoord B G x)⁻¹ * O (proj G (Bundle.Trivial B G) x) * trivialFiberCoord B G x :=
  (rfl)

/-- Evaluating {lean}`trivialGauge hO` at $`(b, g)` gives {lean}`g⁻¹ * O b * g`. -/
@[simp]
theorem trivialGauge_apply_homeomorph {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) (g : G) :
    (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) =
      g⁻¹ * O b * g := by
  simp [trivialGauge_apply]

/-- Along the unit section, {lean}`trivialGauge hO` evaluates to {lean}`O`. -/
@[simp]
theorem trivialGauge_apply_unitSection {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) :
    (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (unitSection B G b) = O b := by
  simp [unitSection_def]

/-- The bundle automorphism $`\Phi_u` of {lean}`trivialGauge hO` acts on $`(b, g)` by left
multiplication {lean}`(b, O b * g)`. -/
theorem gaugeMap_trivialGauge_homeomorph {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) (g : G) :
    gaugeMap (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) =
      ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, O b * g⟩ := by
  rw [gaugeMap_apply, trivialGauge_apply_homeomorph, ManifoldTotalSpace.smul_homeomorph]
  congr 1
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  exact (op_smul_eq_mul _ g).trans (by group)

/-- The bundle automorphism $`\Phi_u` of {lean}`trivialGauge hO` sends {lean}`unitSection B G b` to
$`\operatorname{unitSection}(B, G, b) \cdot O(b)`. -/
theorem gaugeMap_trivialGauge_unitSection {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) :
    gaugeMap (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (unitSection B G b) = op (O b) • unitSection B G b := by
  rw [gaugeMap_apply, trivialGauge_apply_unitSection]

/-- The constant map $`1` gives the identity gauge transformation. -/
@[simp]
theorem trivialGauge_one :
    trivialGauge (B := B) (IB := IB) (IG := IG) (contMDiff_const (c := (1 : G))) = 1 := by
  ext x
  simp [trivialGauge_apply]

/-- Pointwise multiplication of maps $`B \to G` corresponds to multiplication in the gauge group. -/
@[simp]
theorem trivialGauge_mul {O O' : B → G} (hO : ContMDiff IB IG ∞ O) (hO' : ContMDiff IB IG ∞ O') :
    trivialGauge (IB := IB) (IG := IG) (hO.mul hO') =
      trivialGauge (IB := IB) (IG := IG) hO * trivialGauge (IB := IB) (IG := IG) hO' := by
  ext x
  simp only [trivialGauge_apply, Subgroup.coe_mul, Pi.mul_apply]
  group

/-- Pointwise inversion of a map $`B \to G` corresponds to inversion in the gauge group. -/
@[simp]
theorem trivialGauge_inv {O : B → G} (hO : ContMDiff IB IG ∞ O) :
    trivialGauge (IB := IB) (IG := IG) hO.inv = (trivialGauge (IB := IB) (IG := IG) hO)⁻¹ := by
  ext x
  simp only [trivialGauge_apply, Subgroup.coe_inv, Pi.inv_apply]
  group

/-- Every gauge transformation on {lean}`Bundle.Trivial B G` is {name}`trivialGauge` of its
restriction to {lean}`unitSection B G`. -/
theorem eq_trivialGauge_comp_unitSection (u : gaugeGroup G (Bundle.Trivial B G) IB IG) :
    u = trivialGauge (IB := IB) (IG := IG)
      ((contMDiff_of_mem_gaugeGroup u.property).comp
        (contMDiff_unitSection (IB := IB) (IF := IG))) := by
  ext x
  have heq := apply_op_smul_of_mem_gaugeGroup u.property (trivialFiberCoord B G x)
    (unitSection B G (proj G (Bundle.Trivial B G) x))
  rw [op_trivialFiberCoord_smul_unitSection] at heq
  rw [trivialGauge_apply, Function.comp_apply]
  exact heq

/-- Two gauge transformations on {lean}`Bundle.Trivial B G` are equal if they agree along
{lean}`unitSection B G`. -/
theorem gaugeGroup_trivial_ext {u v : gaugeGroup G (Bundle.Trivial B G) IB IG}
    (h : ∀ b : B, u.val (unitSection B G b) = v.val (unitSection B G b)) : u = v := by
  rw [eq_trivialGauge_comp_unitSection u, eq_trivialGauge_comp_unitSection v]
  ext x
  simp only [trivialGauge_apply, Function.comp_apply, h]

variable (B G IB IG) in
/-- *Multiplicative equivalence between smooth maps $`B \to G` and the gauge group of the trivial
principal bundle {lean}`Bundle.Trivial B G`*: forward is {name}`trivialGauge` and inverse is
restriction to {lean}`unitSection B G`. -/
def trivialGaugeEquiv :
    C^∞⟮IB, B; IG, G⟯ ≃* gaugeGroup G (Bundle.Trivial B G) IB IG where
  toFun O := trivialGauge O.contMDiff
  invFun u := ⟨fun b ↦ u.val (unitSection B G b),
    (contMDiff_of_mem_gaugeGroup u.property).comp contMDiff_unitSection⟩
  left_inv O := by
    ext b
    exact trivialGauge_apply_unitSection O.contMDiff b
  right_inv u := (eq_trivialGauge_comp_unitSection u).symm
  map_mul' O O' := trivialGauge_mul O.contMDiff O'.contMDiff

/-- {name}`trivialGaugeEquiv` sends a smooth map {lean}`O` to {lean}`trivialGauge O.contMDiff`. -/
@[simp]
theorem trivialGaugeEquiv_apply (O : C^∞⟮IB, B; IG, G⟯) :
    trivialGaugeEquiv B G IB IG O = trivialGauge O.contMDiff :=
  (rfl)

/-- The inverse of {name}`trivialGaugeEquiv` restricts a gauge transformation to
{lean}`unitSection B G`. -/
@[simp]
theorem trivialGaugeEquiv_symm_apply (u : gaugeGroup G (Bundle.Trivial B G) IB IG) (b : B) :
    (trivialGaugeEquiv B G IB IG).symm u b = u.val (unitSection B G b) :=
  (rfl)

variable [IsManifold IB ∞ B]

/-- *Left gauge action on local potentials*: pulling back
$`\operatorname{unitSectionConnectionForm}(a)` along the inverse gauge automorphism $`\Phi_{u^{-1}}`
(where $`u` being {lean}`trivialGauge hO`) and restricting to the unit section yields
$`\operatorname{Ad}(O) a + (O^{-1})^* \theta`. -/
theorem mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply
    (a : SmoothForm IB B EG 1) {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B)
    (v : TangentSpace IB b) :
    (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IF := IG))
      (SmoothForm.mpullback
        (gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
          (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property))
        (unitSectionConnectionForm IG G a))).val b ![v] =
      HAdd.hAdd (α := EG) (β := EG)
        (Lie.adjointContinuousLinearMap (I := IG) (O b) (a.val b ![v]))
        ((SmoothForm.mpullback (fun y ↦ (O y)⁻¹) hO.inv
          (leftMaurerCartanForm IG G)).val b ![v]) := by
  have hcomp : gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val ∘ unitSection B G =
      fun y ↦ op (O y)⁻¹ • unitSection B G y := by
    funext y
    rw [comp_apply, ← trivialGauge_inv hO, gaugeMap_trivialGauge_unitSection]
  have hf : ContMDiff IB (IB.prod IG) ∞
      (gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val ∘ unitSection B G) :=
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
      (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property)).comp
      (contMDiff_unitSection (IB := IB) (IF := IG))
  have h :=
    (isConnectionForm_unitSectionConnectionForm IG G a).mpullback_op_smul_apply_sub_mpullback_apply
      (s := unitSection B G) (g := fun y ↦ (O y)⁻¹)
      ((contMDiff_unitSection (n := ∞) (IB := IB) (IF := IG) b).mdifferentiableAt (by simp))
      ((hO.inv b).mdifferentiableAt (by simp)) v
  rw [inv_inv, ← SmoothForm.coe_mpullback _ contMDiff_unitSection,
    mpullback_unitSection_unitSectionConnectionForm] at h
  rw [SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr hf (hcomp ▸ hf) hcomp,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact eq_add_of_sub_eq h

/-- *Left gauge action on local curvature*: for a finite-dimensional Lie algebra and boundaryless
base and group models, the curvature (with {lean}`GroupLieAlgebra.bracketCLM IG G`) of
$`(\Phi_{u^{-1}})^* (\operatorname{unitSectionConnectionForm}(a))` pulled back along
{name}`unitSection` is $`\operatorname{Ad}(O) F_a`. -/
theorem mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply
    [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (a : SmoothForm IB B EG 1) {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B)
    (v w : TangentSpace IB b) :
    (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IF := IG))
      (gaugeCurvature (𝔨 := EG) (GroupLieAlgebra.bracketCLM IG G : EG →L[ℝ] EG →L[ℝ] EG)
        (SmoothForm.mpullback
          (gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
            (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property))
          (unitSectionConnectionForm IG G a)))).val b ![v, w] =
      Lie.adjointContinuousLinearMap (I := IG) (O b)
        ((gaugeCurvature (𝔨 := EG)
          (GroupLieAlgebra.bracketCLM IG G : EG →L[ℝ] EG →L[ℝ] EG) a).val b ![v, w]) := by
  let β : EG →L[ℝ] EG →L[ℝ] EG := GroupLieAlgebra.bracketCLM IG G
  have hcurv :=
    (isConnectionForm_unitSectionConnectionForm IG G a).gaugeCurvature_mpullback_gaugeMap_apply
      (β := β) (GroupLieAlgebra.bracketCLM_apply IG G)
      (contMDiff_of_mem_gaugeGroup (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property)
      (unitSection B G b)
      (mfderiv IB (IB.prod IG) (unitSection B G) b v)
      (mfderiv IB (IB.prod IG) (unitSection B G) b w)
  have hF : (gaugeCurvature (𝔨 := EG) β (unitSectionConnectionForm IG G a)).val (unitSection B G b)
        ![mfderiv IB (IB.prod IG) (unitSection B G) b v,
          mfderiv IB (IB.prod IG) (unitSection B G) b w] =
      (gaugeCurvature (𝔨 := EG) β a).val b ![v, w] := by
    rw [← TauCeti.mpullback_apply_pair (I := IB) (I' := IB.prod IG) (F := EG)
        (unitSection B G) _ b v w, ← SmoothForm.coe_mpullback _ contMDiff_unitSection,
      mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm]
  have hu : (((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val (unitSection B G b))⁻¹ = O b := by
    rw [← trivialGauge_inv hO, trivialGauge_apply_unitSection, inv_inv]
  rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair, hcurv, hu]
  -- `Ad(O b)` acts on the fibre `Trivial B EG b` identified with `GroupLieAlgebra IG G`.
  exact congrArg (Lie.adjointContinuousLinearMap (I := IG) (O b)) hF

end Gauge

end TauCeti.PrincipalBundle
