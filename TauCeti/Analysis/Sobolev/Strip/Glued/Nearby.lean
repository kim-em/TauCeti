/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Gluing
public import TauCeti.Analysis.Sobolev.Strip.Glued.GluingMap
import TauCeti.Analysis.Normed.Module.Basic

set_option doc.verso true

/-!
# Gluing onto the kernel of a nearby operator over the strip

Let $`D_1` and $`D_2` be first-order operators over the strip $`\mathbb{R} \times [0, 1]`, from a
Sobolev space $`\operatorname{jetClosure}(p, S)` to $`L^p`, with coefficient fields $`M_1` and
$`M_2`, stabilized by $`\iota_i : S_i \to L^p` so that
$`A_i (\xi, \sigma) = D_i \xi + \iota_i \sigma` has kernel $`E_i`, and let
$`A_R (\xi, \sigma_1, \sigma_2) = D_R \xi + j_R (\sigma_1, \sigma_2)` be the stabilized operator of
the glued coefficient field along a neck of length $`2 R`
($`j_R = \operatorname{gluedStabilizer}(\iota_1, \iota_2, R)`). The gluing map
{name}`TauCeti.StripSobolev.gluingKerMap` of a right inverse $`Q` of $`A_R` identifies
$`E_1 \times E_2` with the kernel of $`A_R` for long necks, and
{name (scope := "TauCeti.Analysis.Sobolev.Strip.Glued.DetLine")}`TauCeti.StripSobolev.gluingDetLineEquiv`
turns it into the isomorphism $`\det D_1 \otimes \det D_2 \simeq \det D_R`.

The operator whose orientation gluing must produce is usually not $`D_R` but a nearby operator $`D`:
the linearization along a pre-glued map, whose coefficient field is within any $`\varepsilon > 0` of
the glued one for long necks (for Floer cylinders,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization")}`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq`).
This file glues onto the kernel of $`A'(\xi, \sigma) = D \xi + j_R \sigma` instead, through a second
right inverse $`Q'` of $`A'`.

* *The gluing map* ({name}`TauCeti.StripSobolev.projGluingKerMap`). It sends $`k \in E_1 \times E_2`
  to $`g - Q'(A'(g))`, where $`g` is the image of $`k` under the gluing map of $`Q`
  ({name}`TauCeti.StripSobolev.coe_projGluingKerMap_apply`). When the gluing map of $`Q` is
  bijective, as it is for long necks, and $`\|Q\| \|A_R - A'\| < 1` and $`\|Q'\| \|A_R - A'\| < 1`,
  it is a bijection onto the kernel of $`A'`
  ({name}`TauCeti.StripSobolev.projGluingKerMap_bijective`);
  for Floer cylinders with domain-dependent data this is
  {name (scope := "TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic")}`TauCeti.SymplecticForm.eventually_forall_projGluingKerMap_bijective_preglue_of_eventually_eq`.
  It is affine in each right inverse separately
  ({forward}`TauCeti.StripSobolev.projGluingKerMap_smul_add_smul_left`,
  {forward}`TauCeti.StripSobolev.projGluingKerMap_smul_add_smul_right`).
* *The determinant-line isomorphism* ({forward}`TauCeti.StripSobolev.projGluingDetLineEquiv`). When
  the stabilized pieces are onto and the gluing map is bijective, it induces the ordered isomorphism
  $`\det D_1 \otimes \det D_2 \simeq \det D` through the stabilizations, an instance of the general
  stabilized gluing isomorphism {name}`ContinuousLinearMap.detLineGluingEquiv`.
* *Independence of the right inverses*
  ({forward}`TauCeti.StripSobolev.exists_pos_projGluingDetLineEquiv_apply_eq_smul`). If for a bound
  $`C` the gluing map is bijective along all right inverses of $`A_R` and of $`A'` of norm at most
  $`C`, then the isomorphisms along any two such pairs differ by a positive factor. The right
  inverses of norm at most $`C` form convex sets, and the gluing map is affine in each of them, so
  moving first the right inverse of $`A'` and then that of $`A_R` along segments joins the two
  gluing maps through isomorphisms
  ({name}`ContinuousLinearMap.exists_pos_detLineGluingEquiv_apply_eq_smul`). So over $`\mathbb{R}`
  the orientation of $`\det D` glued from orientations of $`\det D_1` and $`\det D_2` does not
  depend on the choice of right inverses.

## Main definitions

* {forward}`TauCeti.StripSobolev.projGluingDetLineEquiv`: the ordered isomorphism
  $`\det D_1 \otimes \det D_2 \simeq \det D` induced by a bijective gluing map.

## Main results

* {forward}`TauCeti.StripSobolev.exists_pos_projGluingDetLineEquiv_apply_eq_smul`: the isomorphisms
  along two pairs of right inverses of bounded norm differ by a positive factor.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Sections 3.3 and A.2 (linear gluing, stabilization and
  determinant line bundles).
* A. Floer, H. Hofer, _Coherent orientations for periodic orbit problems in symplectic geometry_,
  Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open MeasureTheory Module TensorProduct
open scoped ENNReal

namespace TauCeti.StripSobolev

open ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]
  {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure}
  {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ} {D : jetClosure p S →L[ℝ] Lp W p stripMeasure}
  {Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}

/-! # The gluing map -/

/-- *The gluing map onto a nearby kernel is affine in the right inverse of $`A_R`.* For right
inverses {lean}`Q₁` and {lean}`Q₂` of the stabilized glued operator $`A_R` and $`a + b = 1`, the
gluing map of $`a Q_1 + b Q_2` ({name}`ContinuousLinearMap.rightInverse_smul_add_smul`) is {lean}`a`
times that of {lean}`Q₁` plus {lean}`b` times that of {lean}`Q₂`. -/
theorem projGluingKerMap_smul_add_smul_left
    {Q₁ Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ₁ : Function.RightInverse Q₁ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ₂ : Function.RightInverse Q₂ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R))) {a b : ℝ}
    (hab : a + b = 1)
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    projGluingKerMap (rightInverse_smul_add_smul hQ₁ hQ₂ hab) hQ' k =
      a • projGluingKerMap hQ₁ hQ' k + b • projGluingKerMap hQ₂ hQ' k := by
  -- The projection along `Q'` is linear, and the gluing map is affine in `Q`.
  simp [projGluingKerMap_apply, gluingKerMap_smul_add_smul hQ₁ hQ₂ hab k]

/-- *The gluing map onto a nearby kernel is affine in the right inverse of $`A'`.* For right
inverses {lean}`Q₁'` and {lean}`Q₂'` of $`A'(\xi, \sigma) = D \xi + j_R \sigma` and $`a + b = 1`,
the gluing map along $`a Q_1' + b Q_2'` ({name}`ContinuousLinearMap.rightInverse_smul_add_smul`) is
{lean}`a` times that along {lean}`Q₁'` plus {lean}`b` times that along {lean}`Q₂'`. -/
theorem projGluingKerMap_smul_add_smul_right
    {Q₁' Q₂' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ₁' : Function.RightInverse Q₁' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ₂' : Function.RightInverse Q₂' (D.coprod (gluedStabilizer ι₁ ι₂ R))) {a b : ℝ}
    (hab : a + b = 1)
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    projGluingKerMap hQ (rightInverse_smul_add_smul hQ₁' hQ₂' hab) k =
      a • projGluingKerMap hQ hQ₁' k + b • projGluingKerMap hQ hQ₂' k := by
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  refine Subtype.ext ?_
  simp only [coe_projGluingKerMap_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    Submodule.coe_add, Submodule.coe_smul]
  module

/-! # The determinant-line isomorphism -/

section DetLine

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂]
  [FiniteDimensional ℝ ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker]
  [FiniteDimensional ℝ ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker]

/-- *The determinant-line isomorphism of gluing onto a nearby operator.* Let the stabilized pieces
$`A_i (\xi, \sigma) = D_i \xi + \iota_i \sigma` be onto, let {lean}`Q` be a right inverse of the
stabilized glued operator $`A_R` and {lean}`Q'` one of $`A'(\xi, \sigma) = D \xi + j_R \sigma`, and
let the gluing map onto the kernel of $`A'` ({name}`TauCeti.StripSobolev.projGluingKerMap`) be
bijective, as it is when {lean}`D` is the linearization along a pre-glued map, for long necks. The
ordered isomorphism

$`\det D_1 \otimes \det D_2 \simeq \det D`

of determinant lines induced by this gluing map through the stabilizations
({name}`ContinuousLinearMap.detLineGluingEquiv`, which carries the Koszul sign of its ordering). -/
noncomputable def projGluingDetLineEquiv
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    (h : Function.Bijective (projGluingKerMap hQ hQ')) :
    (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL :
        jetClosure p S →L[ℝ] Lp W p stripMeasure) :
          jetClosure p S →ₗ[ℝ] Lp W p stripMeasure).detLine ⊗[ℝ]
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL :
        jetClosure p S →L[ℝ] Lp W p stripMeasure) :
          jetClosure p S →ₗ[ℝ] Lp W p stripMeasure).detLine ≃ₗ[ℝ]
      (D : jetClosure p S →ₗ[ℝ] Lp W p stripMeasure).detLine :=
  detLineGluingEquiv h₁ h₂ hQ'.surjective
    (LinearEquiv.ofBijective (projGluingKerMap hQ hQ').toLinearMap h)

/-- {name}`TauCeti.StripSobolev.projGluingDetLineEquiv` is the general stabilized gluing isomorphism
{name}`ContinuousLinearMap.detLineGluingEquiv` of the gluing map onto the kernel of
{lean}`D.coprod (gluedStabilizer ι₁ ι₂ R)`. -/
theorem projGluingDetLineEquiv_def
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    (h : Function.Bijective (projGluingKerMap hQ hQ')) :
    projGluingDetLineEquiv hQ hQ' h₁ h₂ h = detLineGluingEquiv h₁ h₂ hQ'.surjective
      (LinearEquiv.ofBijective (projGluingKerMap hQ hQ').toLinearMap h) :=
  (rfl)

/-- *The gluing isomorphism onto a nearby operator does not depend on the right inverses, up to a
positive factor.* Suppose that for some bound {lean}`C` the gluing map onto the kernel of
$`A'(\xi, \sigma) = D \xi + j_R \sigma` is bijective along all right inverses $`Q` of $`A_R` and
$`Q'` of $`A'` of norm at most {lean}`C`, as it is along a pre-glued map for long necks. Then the
gluing isomorphisms $`\det D_1 \otimes \det D_2 \simeq \det D` along two such pairs $`(Q_1, Q_1')`
and $`(Q_2, Q_2')` differ by a positive factor, so over $`\mathbb{R}` they transport orientations of
$`\det D_1 \otimes \det D_2` to the same orientation of $`\det D`. -/
theorem exists_pos_projGluingDetLineEquiv_apply_eq_smul
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    {C : ℝ} (hC : ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
      (Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
      (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C → Function.Bijective (projGluingKerMap hQ hQ'))
    {Q₁ Q₂ Q₁' Q₂' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ₁ : Function.RightInverse Q₁ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ₂ : Function.RightInverse Q₂ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ₁' : Function.RightInverse Q₁' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ₂' : Function.RightInverse Q₂' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ₁C : ‖Q₁‖ ≤ C) (hQ₂C : ‖Q₂‖ ≤ C) (hQ₁'C : ‖Q₁'‖ ≤ C) (hQ₂'C : ‖Q₂'‖ ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ t,
      projGluingDetLineEquiv hQ₂ hQ₂' h₁ h₂ (hC Q₂ hQ₂ Q₂' hQ₂' hQ₂C hQ₂'C) t =
        c • projGluingDetLineEquiv hQ₁ hQ₁' h₁ h₂ (hC Q₁ hQ₁ Q₁' hQ₁' hQ₁C hQ₁'C) t := by
  -- First move the right inverse of `A'` from `Q₁'` to `Q₂'`, with `Q₁` fixed.
  obtain ⟨c₁, hc₁, h₁t⟩ := exists_pos_detLineGluingEquiv_apply_eq_smul_of_rightInverse h₁ h₂
    (fun _ hQ' ↦ projGluingKerMap hQ₁ hQ')
    (fun _ _ hQ' hQ'' _ _ hab ↦
      LinearMap.ext (projGluingKerMap_smul_add_smul_right hQ₁ hQ' hQ'' hab))
    hQ₁' hQ₂' (hC Q₁ hQ₁ Q₁' hQ₁' hQ₁C hQ₁'C) (hC Q₁ hQ₁ Q₂' hQ₂' hQ₁C hQ₂'C) fun s hs ↦
      hC _ _ _ _ hQ₁C (norm_one_sub_smul_add_smul_le (x := Q₁') (y := Q₂') hQ₁'C hQ₂'C hs)
  -- Then move the right inverse of `A_R` from `Q₁` to `Q₂`, with `Q₂'` fixed: along the segment
  -- the gluing maps are those of the right inverses `(1 - s) Q₁ + s Q₂`, of norm at most `C`.
  obtain ⟨c₂, hc₂, h₂t⟩ := exists_pos_detLineGluingEquiv_apply_eq_smul h₁ h₂ hQ₂'.surjective
    (LinearEquiv.ofBijective (projGluingKerMap hQ₁ hQ₂').toLinearMap
      (hC Q₁ hQ₁ Q₂' hQ₂' hQ₁C hQ₂'C))
    (LinearEquiv.ofBijective (projGluingKerMap hQ₂ hQ₂').toLinearMap
      (hC Q₂ hQ₂ Q₂' hQ₂' hQ₂C hQ₂'C)) fun s hs ↦ by
    convert hC _ (rightInverse_smul_add_smul hQ₁ hQ₂ (sub_add_cancel 1 s)) _ hQ₂'
      (norm_one_sub_smul_add_smul_le (x := Q₁) (y := Q₂) hQ₁C hQ₂C hs) hQ₂'C using 1
    ext k : 1
    exact (projGluingKerMap_smul_add_smul_left hQ₁ hQ₂ hQ₂' (sub_add_cancel 1 s) k).symm
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, fun t ↦ ?_⟩
  rw [projGluingDetLineEquiv_def, projGluingDetLineEquiv_def, h₂t, h₁t, mul_smul]

end DetLine

end TauCeti.StripSobolev
