/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Orientation
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.ComplexReference
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FrameChange
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant sign of the normal operator of a torus

In Taubes's count of pseudoholomorphic curves, an embedded square-zero torus
$`C = \mathbb{C} / \Lambda` enters with a label read from the determinant signs of its normal
operator twisted by its four real sign lines. In the phase frame of a sign character each twisted
operator is an operator

$`D(\sigma) = \partial\operatorname{bar}(\sigma) + (\nu \sigma + \mu \operatorname{conj}(\sigma)) \operatorname{dzbar}`

on the trivial line over $`C` ({name}`TauCeti.torusCauchyRiemannOperator`), with Fredholm
realization $`D : W^{1,p}(C, \mathbb{C}) \to L^p(C, \Lambda^{0,1})`
({name}`TauCeti.torusCauchyRiemannSobolevL`), $`1 < p < \infty`. This file orients the determinant
line $`\det(\ker D) \otimes (\det(\operatorname{coker} D))^*` of $`D`, and so defines its
determinant sign.

* *The canonical orientation.* The operator $`D_0 = \partial\operatorname{bar} + \nu`, with no
  $`\operatorname{conj}(\sigma)` term, is complex linear for multiplication by $`i` on sections and
  on $`(0,1)`-forms ({name}`TauCeti.isComplexLinearMap_torusCauchyRiemannSobolevL`), and $`D - D_0`
  is compact ({name}`TauCeti.isCompactOperator_torusCauchyRiemannSobolevL_sub`). The canonical
  orientation of the determinant line of $`D` ({forward}`TauCeti.torusCanonicalDetLineOrientation`)
  is the complex orientation of $`D_0` transported along the segment of Fredholm operators
  $`D_0 + t (D - D_0)`, $`0 \le t \le 1`
  ({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`).
* *The determinant sign.* Its sign ({name}`Module.Ray.detLineSign`) is the determinant sign of $`D`:
  when $`D` is bijective, $`1` if the canonical orientation is the orientation given by bijectivity
  ({name}`LinearMap.detLineEquivOfBijective`) and $`-1` if it is the opposite one; when $`D` is not
  bijective, $`0`.
* *Invertible segments.* If every operator of the segment is bijective, the sign is $`1`
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective`). In
  particular a bijective complex-linear operator $`\partial\operatorname{bar} + \nu` has sign $`1`
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`), and a complex-linear
  operator never has sign $`-1`
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one`).
* *The orientation as a real Cauchy–Riemann operator.* The canonical orientation of a smooth real
  Cauchy–Riemann operator on any bundle
  ({name}`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is read from its
  complex-linear part, which for $`D` is $`\partial\operatorname{bar} + \nu`, and does not depend on
  the complex-linear reference. So the canonical orientation of $`D` defined here is its canonical
  orientation as a real Cauchy–Riemann operator
  ({forward}`TauCeti.map_detLineCongrOfEq_torusCanonicalDetLineOrientation`), and so is its
  determinant sign, by
  {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation`.
  The signs along invertible segments and of complex-linear operators, and the independence of the
  sign from the exponent and from the atlas, are read off from the general results through this
  comparison. For $`D = D_0` the canonical orientation is the complex orientation of $`D_0`
  ({forward}`TauCeti.torusCanonicalDetLineOrientation_zero`).

* *Independence of the exponent.* For $`1 < p \le p' < \infty`, lowering the exponent identifies the
  determinant lines of the realizations at $`p'` and at $`p`, by elliptic regularity, and carries
  the canonical orientation at $`p'` to that at $`p`
  ({name}`TauCeti.IsRealCauchyRiemannOperator.map_detLineEquivOfRegularity_canonicalDetLineOrientation`).
  Hence the determinant sign does not depend on $`p`
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent`).

Taubes's label $`(\sigma(C), i(C))` of a torus with nondegenerate twisted normal operators is read
from these signs: $`\sigma(C)` is the sign of the untwisted operator, and $`i(C)` the number of
negative signs among the three twisted ones
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Basic")}`TauCeti.twistIndex`).

* *Deformations.* Along a segment of normal operators, with coefficients $`\nu + t (\nu' - \nu)` and
  $`\mu + t (\mu' - \mu)`, the realizations form a segment of operators
  ({name}`TauCeti.torusCauchyRiemannSobolevL_add_smul_sub`), and orientation transport along it
  carries canonical orientations to canonical orientations. So if every operator of the segment is
  bijective, its two ends have the same determinant sign
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`): the sign
  can only change where the normal operator degenerates.
* *Independence of the trivialization.* A change of trivialization by a smooth nowhere vanishing
  $`e` turns $`D` into the operator $`D'` with coefficients
  $`\nu + \partial\operatorname{bar}(e) / e` and $`\mu \operatorname{conj}(e) / e`, with
  $`D \circ e = e \circ D'`
  ({name}`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`). Multiplication by $`e`
  commutes with multiplication by $`i` and also conjugates the complex-linear references, so the
  induced isomorphism of determinant lines carries the canonical orientation of $`D'` to that of
  $`D` ({forward}`TauCeti.map_detLineCongr_torusCanonicalDetLineOrientation`), and the two
  determinant signs agree
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_frame`). In particular the
  phase frames of two lifts of a sign character give the same sign
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted`), so the sign
  of the operator twisted by a sign character depends on the character alone. The sign is the same
  at every exponent $`1 < p < \infty`.
* *Independence of the atlas.* The changes of atlas between two finite bundle atlases $`A` and $`A'`
  of the trivial line carry the canonical orientation for $`A` to that for $`A'`
  ({name}`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv`),
  and the two determinant signs agree
  ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`). So the sign is an
  invariant of the operator, not of the atlas used to build its Sobolev spaces.

## Main definitions

* {forward}`TauCeti.TorusDetLineRay`: the orientations of the determinant line of the realization.
* {forward}`TauCeti.torusCanonicalDetLineOrientation`: the complex orientation of
  $`\partial\operatorname{bar} + \nu` transported along the segment to
  $`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}`.

## Main results

* {forward}`TauCeti.map_detLineCongrOfEq_torusCanonicalDetLineOrientation`,
  {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation`:
  the canonical orientation and the determinant sign are those of the operator as a real
  Cauchy–Riemann operator.
* {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective`: the
  determinant sign is $`1` along an invertible segment.
* {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`: the
  determinant sign is constant along a segment of nondegenerate normal operators.
* {forward}`TauCeti.torusCanonicalDetLineOrientation_zero`: the canonical orientation of the
  complex-linear operator $`\partial\operatorname{bar} + \nu` is its complex orientation.
* {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`: a nondegenerate
  complex-linear operator has determinant sign $`1`.
* {forward}`TauCeti.map_detLineCongr_torusCanonicalDetLineOrientation`: a change of trivialization
  carries the canonical orientation to the canonical orientation.
* {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_frame`,
  {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted`: the determinant
  sign does not depend on the trivialization, nor on the lift of a sign character.
* {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`: the determinant sign
  does not depend on the finite bundle atlas.
* {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent`: the determinant
  sign does not depend on the exponent.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893 (the determinant signs of the twisted normal operators of tori).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 and Appendix A.2 (orientations of determinant lines through the complex-linear part)
  and Theorem C.1.10 (regularity of kernel and cokernel).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- The orientations ({name}`Module.Ray`) of the determinant line of the realization
$`D : W^{1,p} \to L^p` of the normal operator
$`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` of a torus, the type of
{forward}`TauCeti.torusCanonicalDetLineOrientation`. The name keeps the type of that definition
small: its unfolding repeats the realization in a long tower of instances, which elaboration would
otherwise walk term by term whenever it unifies an application of the definition. -/
abbrev TorusDetLineRay : Type :=
  Module.Ray ℝ (torusCauchyRiemannSobolevL A hν hμ p :
    SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine

/-- The *canonical orientation* of the determinant line of the realization $`D : W^{1,p} \to L^p` of
the normal operator $`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` of a torus,
$`1 < p < \infty`: the complex orientation of the realization $`D_0` of the complex-linear operator
$`\partial\operatorname{bar} + \nu` transported along the segment of Fredholm operators
$`D_0 + t (D - D_0)`, $`0 \le t \le 1`
({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). Its sign
({name}`Module.Ray.detLineSign`) is the determinant sign of $`D`. -/
def torusCanonicalDetLineOrientation (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TorusDetLineRay A hν hμ p :=
  (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).canonicalDetLineOrientation
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)

/-- The canonical orientation of the normal operator of a torus is the canonical orientation of its
realization as a compact perturbation of the complex-linear realization of
$`\partial\operatorname{bar} + \nu`. -/
theorem torusCanonicalDetLineOrientation_def (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusCanonicalDetLineOrientation A hν hμ hp hp_top =
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).canonicalDetLineOrientation
        (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
        (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top) :=
  (rfl)

/-- *The canonical orientation read from $`\partial\operatorname{bar}`.* The canonical orientation
of the normal operator $`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` of a torus,
built from the complex-linear reference $`\partial\operatorname{bar} + \nu`, is also the canonical
orientation built from the reference $`\partial\operatorname{bar}`: both references are complex
linear and differ from the operator by compact operators
({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). -/
theorem torusCanonicalDetLineOrientation_eq_canonicalDetLineOrientation_zero (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    torusCanonicalDetLineOrientation A hν hμ hp hp_top =
      (isComplexLinearMap_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) contMDiff_const
        p).canonicalDetLineOrientation
        (isFredholm_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
          contMDiff_const p hp hp_top)
        (isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A hν p hμ
          contMDiff_const contMDiff_const hp_top) := by
  rw [torusCanonicalDetLineOrientation_def]
  exact IsComplexLinearMap.canonicalDetLineOrientation_congr
    (J := SobolevSection.almostComplexStructure A volume p 1)
    (J' := zeroOneSobolevSections.almostComplexStructure A volume p 0)
    SobolevSection.continuous_almostComplexStructure
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) contMDiff_const p)
    (isFredholm_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A hν p hμ
      contMDiff_const contMDiff_const hp_top)

variable {A hν hμ}

/-- *The canonical orientation of the normal operator of a torus is its canonical orientation as a
real Cauchy–Riemann operator.* The canonical orientation of
$`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` defined here is read from the
complex-linear reference $`\partial\operatorname{bar} + \nu`; the canonical orientation of a smooth
real Cauchy–Riemann operator
({name}`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is read from its
complex-linear part, and it can be read from any smooth complex-linear reference
({name}`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`). The realizations of
the references, and of the operator, agree ({name}`TauCeti.torusCauchyRiemannSobolevL_def`), and the
identification of their determinant lines ({name}`LinearMap.detLineCongrOfEq`) carries the one
canonical orientation to the other. -/
theorem map_detLineCongrOfEq_torusCanonicalDetLineOrientation (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray.map (LinearMap.detLineCongrOfEq
        (congrArg ((↑) : (SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0) →
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)
          (torusCauchyRiemannSobolevL_def A hν hμ p)))
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top) =
      (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation A
        (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hp hp_top := by
  have hD₀ := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) ν fun _ ↦ 0
  have hD₀s := contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν
    (contMDiff_const (c := (0 : ℂ)))
  have hD₀c := isComplexLinearOperator_torusCauchyRiemannOperator (Λ := Λ) ν
  rw [(isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation_eq A
      (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hD₀ hD₀s hD₀c hp
      hp_top,
    torusCanonicalDetLineOrientation_def, LinearMap.detLineCongrOfEq_eq_detLineCongr]
  -- This is the naturality of the canonical orientation along the identity isomorphisms, which
  -- intertwine the two realizations of the reference `∂bar + ν` and of the operator.
  refine Eq.trans ?_ (IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c)
    (IsRealCauchyRiemannOperator.isFredholm_sobolevL A hD₀ hD₀s hp hp_top)
    (IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub A hD₀ hD₀s _ _ volume hp_top)
    (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (by ext; simp [torusCauchyRiemannSobolevL_def])
    (by ext; simp [torusCauchyRiemannSobolevL_def]))
  have h₁ : (ContinuousLinearEquiv.refl ℝ (SobolevSection A volume p 1)).toLinearEquiv =
      LinearEquiv.refl ℝ _ := by ext; rfl
  have h₂ : (ContinuousLinearEquiv.refl ℝ (zeroOneSobolevSections A volume p 0)).toLinearEquiv =
      LinearEquiv.refl ℝ _ := by ext; rfl
  simp only [h₁, h₂]

/-- *The determinant sign of the normal operator of a torus is its determinant sign as a real
Cauchy–Riemann operator*, by
{name}`TauCeti.map_detLineCongrOfEq_torusCanonicalDetLineOrientation`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      ((isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation A
        (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hp
        hp_top).detLineSign :=
  (Module.Ray.detLineSign_map_detLineCongrOfEq _ _).symm.trans
    (congrArg _ (map_detLineCongrOfEq_torusCanonicalDetLineOrientation hp hp_top))

variable (A hν) in
/-- *The canonical orientation of a complex-linear operator.* For $`\mu = 0` the normal operator is
the complex-linear operator $`\partial\operatorname{bar} + \nu`, and its canonical orientation is
the complex orientation of its realization
({name}`TauCeti.IsComplexLinearMap.complexDetLineOrientation`). -/
theorem torusCanonicalDetLineOrientation_zero (hp : 1 < p) (hp_top : p ≠ ⊤) :
    haveI hF := isFredholm_torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p
      hp hp_top
    haveI := hF.finite_ker
    haveI := hF.finite_coker
    torusCanonicalDetLineOrientation A hν (μ := fun _ ↦ 0) contMDiff_const hp hp_top =
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).complexDetLineOrientation := by
  have hD₀ := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) ν fun _ ↦ 0
  have hD₀s := contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν
    (contMDiff_const (c := (0 : ℂ)))
  have hD₀c := isComplexLinearOperator_torusCauchyRiemannOperator (Λ := Λ) ν
  have hF₀ := isFredholm_torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p hp
    hp_top
  have := hF₀.finite_ker
  have := hF₀.finite_coker
  have hF := IsRealCauchyRiemannOperator.isFredholm_sobolevL A hD₀ hD₀s hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  -- Both sides are carried to the canonical and the complex orientations of the same operator
  -- written as a generic realization, and these agree.
  refine (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg ((↑) :
    (SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0) →
      SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)
    (torusCauchyRiemannSobolevL_def A hν contMDiff_const p)))).injective ?_
  rw [map_detLineCongrOfEq_torusCanonicalDetLineOrientation,
    IsRealCauchyRiemannOperator.canonicalDetLineOrientation_of_isComplexLinearOperator A hD₀ hD₀s
      hD₀c hp hp_top, LinearMap.detLineCongrOfEq_eq_detLineCongr,
    IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation _ _ _
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
      (IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c)
      (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- *The determinant sign along an invertible segment.* Let $`D_0` and $`D` be the realizations of
$`\partial\operatorname{bar} + \nu` and
$`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}`. If every operator
$`D_0 + t (D - D_0)`, $`0 \le t \le 1`, is bijective, then the determinant sign of $`D` is $`1`:
transport along invertible operators carries the complex orientation of $`D_0` to the orientation
given by bijectivity. -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Bijective ⇑(torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p +
        t • (torusCauchyRiemannSobolevL A hν hμ p -
          torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p))) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign = 1 := by
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  simp only [torusCauchyRiemannSobolevL_def] at hb
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_of_forall_bijective A _
    _ (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν fun _ ↦ 0)
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν contMDiff_const)
    (isComplexLinearOperator_torusCauchyRiemannOperator ν) hp hp_top hb

/-- *A nondegenerate complex-linear operator has determinant sign $`1`.* If the realization of the
complex-linear operator $`\partial\operatorname{bar} + \nu` is bijective, its determinant sign is
$`1`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : Function.Bijective
      ⇑(torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)) :
    (torusCanonicalDetLineOrientation A hν (μ := fun _ ↦ 0) contMDiff_const hp hp_top).detLineSign =
      1 :=
  detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective (A := A) (hν := hν)
    (μ := fun _ ↦ 0) (hμ := contMDiff_const) hp hp_top fun t _ ↦ by
    simpa using hb

/-! ### Independence of the trivialization -/

section Frame

open ComplexConjugate SmoothAlmostComplexStructure

/-- *The canonical orientation does not depend on the trivialization.* Let {lean}`e` be smooth and
nowhere vanishing, and let $`\nu' = \nu + \partial\operatorname{bar}(e) / e` and
$`\mu' = \mu \operatorname{conj}(e) / e` be the coefficients of the normal operator
$`D = \partial\operatorname{bar} + \nu + \mu \operatorname{conj}` in the trivialization changed by
{lean}`e`, so that $`D \circ e = e \circ D'`
({name}`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`). Then the induced
isomorphism of determinant lines ({name}`LinearMap.detLineCongr`) carries the canonical orientation
of $`D'` to that of $`D`. Multiplication by {lean}`e` commutes with multiplication by $`i`
({name}`TauCeti.torusFrameSobolevEquiv_almostComplexStructure`,
{name}`TauCeti.torusFrameZeroOneEquiv_almostComplexStructure`) and conjugates the complex-linear
references $`\partial\operatorname{bar} + \nu'` and $`\partial\operatorname{bar} + \nu` as well, so
this is the naturality of the canonical orientation
({name}`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`). -/
theorem map_detLineCongr_torusCanonicalDetLineOrientation
    {ν' μ' e : ℂ ⧸ Λ → ℂ}
    (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray.map ((torusCauchyRiemannSobolevL A hν's hμ's p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLineCongr
        (torusFrameSobolevEquiv A p he he₀).toLinearEquiv
        (torusFrameZeroOneEquiv A p he he₀).toLinearEquiv
        (LinearMap.ext fun w ↦ torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's
          hμ's he he₀ hν' hμ' hp_top w))
      (torusCanonicalDetLineOrientation A hν's hμ's hp hp_top) =
      torusCanonicalDetLineOrientation A hν hμ hp hp_top := by
  rw [torusCanonicalDetLineOrientation_def, torusCanonicalDetLineOrientation_def]
  exact IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν's p)
    (isFredholm_torusCauchyRiemannSobolevL A hν's contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν's p hμ's hp_top)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (torusFrameSobolevEquiv A p he he₀) (torusFrameZeroOneEquiv A p he he₀)
    (torusFrameSobolevEquiv_almostComplexStructure he he₀)
    (torusFrameZeroOneEquiv_almostComplexStructure he he₀)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν contMDiff_const hν's
      contMDiff_const he he₀ hν' (fun x ↦ by rw [zero_mul, zero_div]) hp_top)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ'
      hp_top)

/-- *The determinant sign does not depend on the trivialization.* The normal operators
$`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` and
$`\partial\operatorname{bar} + \nu' + \mu' \operatorname{conj}` with
$`\nu' = \nu + \partial\operatorname{bar}(e) / e` and $`\mu' = \mu \operatorname{conj}(e) / e`, for
a smooth nowhere vanishing {lean}`e`, have the same determinant sign.
-/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_frame
    {ν' μ' e : ℂ ⧸ Λ → ℂ}
    (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν's hμ's hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  rw [← map_detLineCongr_torusCanonicalDetLineOrientation hν's hμ's he he₀ hν' hμ' hp hp_top,
    Module.Ray.detLineSign_map_detLineCongr]

open Complex
open scoped Real

/-- *The determinant sign of a twisted operator does not depend on the lift of its sign character.*
Let {lean}`c` and {lean}`c'` be real linear forms lifting the same sign character {lean}`χ` of
{lean}`Λ`, and let $`\nu, \mu` and $`\nu', \mu'` be the coefficients of
$`\partial\operatorname{bar} + \nu_0 + \mu_0 \operatorname{conj}` in the phase frames $`e_c` and
$`e_c'` ({name}`TauCeti.phaseKernelEquiv`): $`\nu = \nu_0 + \pi i (c(1) + i c(i))`,
$`\mu = \mu_0 e_{-2c}`, $`\nu' = \nu_0 + \pi i (c'(1) + i c'(i))` and $`\mu' = \mu_0 e_{-2c'}` on
$`\mathbb{C}`. Then the two periodic operators have the same determinant sign, since they differ by
the change of trivialization by the periodic phase $`e_{c' - c}` ({name}`TauCeti.torusLinearPhase`).
So the determinant sign of the operator twisted by {lean}`χ` is a function of {lean}`χ` alone. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    {χ : Λ →+ ZMod 2} {c c' : ℂ →L[ℝ] ℝ}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z)
    (hν₀' : ∀ z : ℂ, ν' z = ν₀ z + π * I * (c' 1 + I * c' I))
    (hμ₀' : ∀ z : ℂ, μ' z = μ₀ z * linearPhase (-2 • c') z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν's hμ's hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign :=
  detLineSign_torusCanonicalDetLineOrientation_eq_of_frame hν's hμ's
    (contMDiff_torusLinearPhase (cexp_sub_eq_one_of_signTwisted hc hc'))
    (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc'))
    (eq_add_dbarFunction_torusLinearPhase_div hc hc' hν₀ hν₀')
    (eq_mul_conj_torusLinearPhase_div hc hc' hμ₀ hμ₀') hp hp_top

end Frame

/-! ### Independence of the atlas -/

section Atlas

variable {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}

variable (A A') in
/-- *The determinant sign does not depend on the atlas.* The realizations of the normal operator
$`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` of a torus on any two finite bundle
atlases of the trivial line have the same determinant sign, $`1 < p < \infty`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_atlas A _ _ A' hp
    hp_top

end Atlas

/-- The determinant sign of the canonical orientation depends only on the coefficients, not on the
proofs of their smoothness. -/
theorem detLineSign_torusCanonicalDetLineOrientation_congr {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hνν' : ν = ν') (hμμ' : μ = μ') (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign := by
  subst hνν' hμμ'
  rfl

/-- *A complex-linear operator has no negative determinant sign.* If $`\mu = 0`, the normal operator
$`\partial\operatorname{bar} + \nu` is complex linear and its canonical orientation is its complex
orientation, so its determinant sign is $`1` when it is bijective and $`0` otherwise, never $`-1`.
-/
theorem detLineSign_torusCanonicalDetLineOrientation_ne_neg_one (h : ∀ x, μ x = 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) : (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign ≠ -1 := by
  rw [detLineSign_torusCanonicalDetLineOrientation_congr hν contMDiff_const rfl (funext h) hp
    hp_top]
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_ne_neg_one A _ _
    (isComplexLinearOperator_torusCauchyRiemannOperator ν) hp hp_top

/-- *The determinant sign is constant along nondegenerate segments.* Let $`D` and $`D'` be the
realizations of the normal operators $`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}`
and $`\partial\operatorname{bar} + \nu' + \mu' \operatorname{conj}` of a torus, $`1 < p < \infty`.
If every operator $`D + t(D' - D)`, $`0 \le t \le 1`, the realization of the normal operator with
coefficients $`\nu + t (\nu' - \nu)` and $`\mu + t (\mu' - \mu)`
({name}`TauCeti.torusCauchyRiemannSobolevL_add_smul_sub`), is bijective, then $`D` and $`D'` have
the same determinant sign (in the namespace {name}`TauCeti.IsRealCauchyRiemannOperator`,
{name (full := TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective)}`detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective`).
So the determinant sign of a torus can only change where its normal operator degenerates. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective ⇑(torusCauchyRiemannSobolevL A hν hμ p +
      t • (torusCauchyRiemannSobolevL A hν' hμ' p - torusCauchyRiemannSobolevL A hν hμ p))) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign := by
  -- The segment of coefficients, whose realizations are the segment of operators.
  have hνt (t : ℝ) := hν.add_mul_sub hν' (t : ℂ)
  have hμt (t : ℝ) := hμ.add_mul_sub hμ' (t : ℂ)
  have hseg (t : ℝ) := torusCauchyRiemannSobolevL_add_smul_sub A hν hμ p hν' hμ' t (hνt t) (hμt t)
  have hc : ContinuousOn (fun t : ℝ ↦ torusCauchyRiemannSobolevL A (hνt t) (hμt t) p)
      (uIcc 0 1) := by
    have hl : Continuous (AffineMap.lineMap (k := ℝ) (torusCauchyRiemannSobolevL A hν hμ p)
        (torusCauchyRiemannSobolevL A hν' hμ' p)) := AffineMap.lineMap_continuous
    refine hl.continuousOn.congr fun t _ ↦ ?_
    rw [hseg, AffineMap.lineMap_apply_module', add_comm]
  simp only [torusCauchyRiemannSobolevL_def] at hseg hb hc
  have key :=
    IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective A
    (fun t ↦ isRealCauchyRiemannOperator_torusCauchyRiemannOperator _ _)
    (fun t ↦ contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl (hνt t) (hμt t)) hc
    (fun t ht ↦ by simpa only [hseg] using hb t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)) hp
    hp_top
  -- The ends of the segment are the two operators.
  rw [detLineSign_torusCanonicalDetLineOrientation_congr (hνt 0) (hμt 0)
      (funext fun x ↦ by simp) (funext fun x ↦ by simp) hp hp_top,
    detLineSign_torusCanonicalDetLineOrientation_congr (hν := hν') (hμ := hμ') (hνt 1) (hμt 1)
      (funext fun x ↦ by simp) (funext fun x ↦ by simp) hp hp_top,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact key

/-! ### Independence of the exponent -/

section Exponent

/-- *The determinant sign does not depend on the exponent.* For $`1 < p, p' < \infty`, the
determinant signs of the realizations $`W^{1,p} \to L^p` and $`W^{1,p'} \to L^{p'}` of the normal
operator $`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` of a torus, read against
their canonical orientations, agree. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hp' : 1 < p') (hp'_top : p' ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp' hp'_top).detLineSign := by
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_exponent A _ _ hp
    hp_top hp' hp'_top

end Exponent

end TauCeti
