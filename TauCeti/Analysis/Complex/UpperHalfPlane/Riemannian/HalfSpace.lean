/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Prod
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Congr
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper half-plane and half-space metrics

The coordinate map $`x + iy \mapsto (x, y)` identifies the Poincaré metric on the complex upper
half-plane with the two-dimensional upper half-space metric. The identification is a Riemannian
isometry ({forward}`TauCeti.UpperHalfPlane.upperHalfSpaceIsometry`): its differential preserves the
Euclidean inner product and its base map preserves height, so both tensors are the same Euclidean
tensor divided by squared height.

Once {name}`TauCeti.isRiemannianManifold_upperHalfPlane` identifies Mathlib's hyperbolic distance on
$`\mathbb{H}` with the Riemannian distance of the Poincaré metric,
{forward (full := TauCeti.UpperHalfPlane.upperHalfSpaceIsometry)}`upperHalfSpaceIsometry` upgrades
to:

* *Transported isometry-group actions
  ({forward (full := TauCeti.UpperHalfPlane.glToUpperHalfSpaceIsom)}`glToUpperHalfSpaceIsom`,
  {forward (full := TauCeti.UpperHalfPlane.pglToUpperHalfSpaceIsom)}`pglToUpperHalfSpaceIsom`,
  {forward (full := TauCeti.UpperHalfPlane.slToUpperHalfSpaceIsom)}`slToUpperHalfSpaceIsom`,
  {forward (full := TauCeti.UpperHalfPlane.pslToUpperHalfSpaceIsom)}`pslToUpperHalfSpaceIsom`):*
  conjugating {forward_lean (ns := TauCeti.UpperHalfPlane)}`glToIsom` along
  {forward_lean (ns := TauCeti.UpperHalfPlane)}`upperHalfSpaceIsometry.isomCongr` transports the
  $`\operatorname{GL}(2, \mathbb{R})`, $`\operatorname{PGL}(2, \mathbb{R})`,
  $`\operatorname{SL}(2, R)`, and $`\operatorname{PSL}(2, R)` actions to smooth Riemannian
  isometries of {forward_lean (ns := TauCeti.UpperHalfPlane)}`UpperHalfSpace ℝ`.
* *Metric comparison
  ({forward}`TauCeti.UpperHalfPlane.upperHalfSpaceIsometryEquiv`):*
  equipping {forward_lean (ns := TauCeti.UpperHalfPlane)}`UpperHalfSpace ℝ` with
  {name}`TauCeti.MetricSpace.ofRiemannianMetric`,
  {forward (full := TauCeti.UpperHalfPlane.upperHalfSpaceIsometry)}`upperHalfSpaceIsometry` induces
  an isometric equivalence $`\mathbb{H} \simeq_{i} \operatorname{UpperHalfSpace}(\mathbb{R})` with
  Mathlib's hyperbolic metric on $`\mathbb{H}`.
* *Curvature and {name (full := TauCeti.HyperbolicMetric)}`HyperbolicMetric`
  ({forward}`UpperHalfPlane.curvatureTensor_eq`, {forward}`TauCeti.UpperHalfPlane.hyperbolicMetric`,
  {forward}`TauCeti.UpperHalfPlane.isHyperbolic`):* transporting the half-space curvature tensor
  along {forward (full := TauCeti.UpperHalfPlane.upperHalfSpaceIsometry)}`upperHalfSpaceIsometry`
  proves that the Poincaré metric has constant curvature $`-1`, and combining this with completeness
  packages it as a {name}`TauCeti.HyperbolicMetric`.

## Main definitions

* {forward}`TauCeti.UpperHalfPlane.upperHalfSpaceIsometry`: the smooth Riemannian isometry
  {forward_lean (ns := TauCeti.UpperHalfPlane)}`ℍ → UpperHalfSpace ℝ` given by
  $`x + iy \mapsto (x, y)`.
* {forward}`TauCeti.UpperHalfPlane.hyperbolicMetric`: the Poincaré metric on $`\mathbb{H}` packaged
  as a {name}`TauCeti.HyperbolicMetric`.
* {forward}`TauCeti.UpperHalfPlane.glToUpperHalfSpaceIsom`,
  {forward (full := TauCeti.UpperHalfPlane.pglToUpperHalfSpaceIsom)}`pglToUpperHalfSpaceIsom`,
  {forward (full := TauCeti.UpperHalfPlane.slToUpperHalfSpaceIsom)}`slToUpperHalfSpaceIsom`,
  {forward (full := TauCeti.UpperHalfPlane.pslToUpperHalfSpaceIsom)}`pslToUpperHalfSpaceIsom`:
  transported homomorphisms from $`\operatorname{GL}(2, \mathbb{R})`,
  $`\operatorname{PGL}(2, \mathbb{R})`, $`\operatorname{SL}(2, R)`, and $`\operatorname{PSL}(2, R)`
  into
  {forward_lean (ns := TauCeti.UpperHalfPlane)}`Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)`.
* {forward}`TauCeti.UpperHalfPlane.upperHalfSpaceIsometryEquiv`: the metric equivalence
  $`\mathbb{H} \simeq_{i} \operatorname{UpperHalfSpace}(\mathbb{R})` when
  {forward_lean (ns := TauCeti.UpperHalfPlane)}`UpperHalfSpace ℝ` carries
  {name}`TauCeti.MetricSpace.ofRiemannianMetric`.

## Main results

* {forward}`TauCeti.UpperHalfPlane.hasConstantSectionalCurvature` and
  {forward}`UpperHalfPlane.curvatureTensor_eq`: constant curvature $`-1` of the Poincaré metric.
* {forward}`TauCeti.UpperHalfPlane.isHyperbolic`:
  {forward_lean (ns := TauCeti.UpperHalfPlane)}`IsHyperbolic (I := 𝓘(ℝ, ℂ)) (M := ℍ)`.
* {forward}`TauCeti.UpperHalfPlane.riemannianEDist_eq_edist_upperHalfSpaceIsometry_symm`: comparison
  of Mathlib's hyperbolic distance on $`\mathbb{H}` with
  {name (full := Manifold.riemannianEDist)}`riemannianEDist` on
  {forward_lean (ns := TauCeti.UpperHalfPlane)}`UpperHalfSpace ℝ`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 3
  (the upper half-plane and upper half-space models).
* Svetlana Katok, _Fuchsian Groups_, University of Chicago Press (1992), §§1.1–1.2.
-/

public section

open Bundle Manifold CovariantDerivative
open scoped ContDiff Manifold UpperHalfPlane

noncomputable section

namespace TauCeti.UpperHalfPlane

open Complex (equivRealProdL2)

private def halfSpaceEquiv : ℍ ≃ UpperHalfSpace ℝ where
  toFun z := UpperHalfSpace.mk (equivRealProdL2 z) (by simpa using z.im_pos)
  invFun p := ⟨equivRealProdL2.symm p, by simpa using UpperHalfSpace.height_pos p⟩
  left_inv z := by
    apply _root_.UpperHalfPlane.ext
    simpa only [UpperHalfSpace.coe_mk] using equivRealProdL2.symm_apply_apply (z : ℂ)
  right_inv p := by
    apply UpperHalfSpace.ext
    simpa only [UpperHalfSpace.coe_mk] using equivRealProdL2.apply_symm_apply
      (p : WithLp 2 (ℝ × ℝ))

private theorem coe_halfSpaceEquiv (z : ℍ) :
    (halfSpaceEquiv z : WithLp 2 (ℝ × ℝ)) = equivRealProdL2 z :=
  UpperHalfSpace.coe_mk _ _

private theorem height_halfSpaceEquiv (z : ℍ) :
    UpperHalfSpace.height (halfSpaceEquiv z) = z.im := by
  simp [← UpperHalfSpace.snd_coe, coe_halfSpaceEquiv]

private theorem coe_halfSpaceEquiv_symm (p : UpperHalfSpace ℝ) :
    (halfSpaceEquiv.symm p : ℂ) = equivRealProdL2.symm p := rfl

private theorem contMDiff_halfSpaceEquiv :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞ halfSpaceEquiv := by
  apply UpperHalfSpace.contMDiff_coe_comp_iff.mp
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ _root_.UpperHalfPlane.coe :=
    fun _ ↦ contMDiffAt_extChartAt
  simpa only [Function.comp_def, coe_halfSpaceEquiv] using
    equivRealProdL2.contDiff.contMDiff.comp hcoe

private theorem contMDiff_halfSpaceEquiv_symm :
    ContMDiff 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, ℂ) ∞ halfSpaceEquiv.symm := by
  apply ContMDiff.of_comp_isOpenEmbedding _root_.UpperHalfPlane.isOpenEmbedding_coe
  simpa only [Function.comp_def, coe_halfSpaceEquiv_symm] using
    equivRealProdL2.symm.contDiff.contMDiff.comp (UpperHalfSpace.contMDiff_coe.of_le le_top)

private theorem differential_halfSpaceEquiv (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (halfSpaceEquiv z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) halfSpaceEquiv z v) =
      equivRealProdL2 (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v) := by
  have hmdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) halfSpaceEquiv z :=
    (contMDiff_halfSpaceEquiv z).mdifferentiableAt (by simp)
  have hfderiv : HasFDerivAt
      (extChartAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (halfSpaceEquiv z) ∘ halfSpaceEquiv ∘
        _root_.UpperHalfPlane.ofComplex)
      equivRealProdL2.toContinuousLinearMap (z : ℂ) :=
    equivRealProdL2.hasFDerivAt.congr_of_eventuallyEq <|
      by simpa [Function.comp_def, UpperHalfSpace.chartAt_apply, coe_halfSpaceEquiv] using
        (_root_.UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp equivRealProdL2
  rw [z.tangentSpaceCastModel_mfderiv_apply hmdiff v, hfderiv.fderiv]
  simp

/-- The coordinate identification $`x + iy \mapsto (x, y)` is a Riemannian isometry from the
Poincaré upper half-plane to the two-dimensional hyperbolic upper half-space. -/
def upperHalfSpaceIsometry :
    RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ℍ (UpperHalfSpace ℝ) where
  toEquiv := halfSpaceEquiv
  contMDiff_toFun := contMDiff_halfSpaceEquiv
  contMDiff_invFun := contMDiff_halfSpaceEquiv_symm
  inner_mfderiv' z v w := by
    -- The source inner product is the installed Poincaré tensor; the bundled map has
    -- underlying function `halfSpaceEquiv`, so its differential lemma applies here.
    change inner ℝ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) halfSpaceEquiv z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) halfSpaceEquiv z w) =
      poincareRiemannianMetric.inner z v w
    rw [UpperHalfSpace.inner_def, differential_halfSpaceEquiv, differential_halfSpaceEquiv,
      _root_.UpperHalfPlane.poincareRiemannianMetric_inner]
    simp [height_halfSpaceEquiv, WithLp.prod_inner_apply, Complex.inner]

/-- The identification with half-space sends a point to its real and imaginary coordinates. -/
@[simp]
theorem _root_.UpperHalfPlane.coe_upperHalfSpaceIsometry_apply (z : ℍ) :
    (upperHalfSpaceIsometry z : WithLp 2 (ℝ × ℝ)) = WithLp.toLp 2 (z.re, z.im) := by
  -- Reduce the bundled map's coercion to its defining equivalence before rewriting coordinates.
  change (halfSpaceEquiv z : WithLp 2 (ℝ × ℝ)) = _
  simpa only [Complex.equivRealProdL2_apply,
    _root_.UpperHalfPlane.coe_re, _root_.UpperHalfPlane.coe_im] using coe_halfSpaceEquiv z

/-- The identification with half-space preserves height. -/
@[simp]
theorem _root_.UpperHalfPlane.height_upperHalfSpaceIsometry_apply (z : ℍ) :
    UpperHalfSpace.height (upperHalfSpaceIsometry z) = z.im :=
  height_halfSpaceEquiv z

/-- The inverse identification sends $`(x, y)` to $`x + iy`. -/
@[simp]
theorem coe_upperHalfSpaceIsometry_symm_apply (p : UpperHalfSpace ℝ) :
    (upperHalfSpaceIsometry.symm p : ℂ) =
      ((p : WithLp 2 (ℝ × ℝ)).fst : ℂ) + UpperHalfSpace.height p * Complex.I := by
  have h := congrArg UpperHalfSpace.coe (upperHalfSpaceIsometry.apply_symm_apply p)
  rw [_root_.UpperHalfPlane.coe_upperHalfSpaceIsometry_apply] at h
  apply Complex.ext
  · simpa using congrArg WithLp.fst h
  · simpa using congrArg WithLp.snd h

/-- The inverse identification recovers the horizontal coordinate as the real part. -/
@[simp]
theorem re_upperHalfSpaceIsometry_symm_apply (p : UpperHalfSpace ℝ) :
    (upperHalfSpaceIsometry.symm p).re = (p : WithLp 2 (ℝ × ℝ)).fst := by
  have h := congrArg Complex.re (coe_upperHalfSpaceIsometry_symm_apply p)
  rw [_root_.UpperHalfPlane.coe_re] at h
  simpa using h

/-- The inverse identification recovers height as the imaginary part. -/
@[simp]
theorem im_upperHalfSpaceIsometry_symm_apply (p : UpperHalfSpace ℝ) :
    (upperHalfSpaceIsometry.symm p).im = UpperHalfSpace.height p := by
  have h := congrArg Complex.im (coe_upperHalfSpaceIsometry_symm_apply p)
  rw [_root_.UpperHalfPlane.coe_im] at h
  simpa using h

/-- In model coordinates, the differential sends a tangent vector to its real and imaginary
parts. -/
theorem _root_.UpperHalfPlane.tangentSpaceCastModel_mfderiv_upperHalfSpaceIsometry
    (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (upperHalfSpaceIsometry z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) upperHalfSpaceIsometry z v) =
      WithLp.toLp 2 ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z v).re,
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v).im) := by
  -- The defining equivalence and the bundled isometry are the same function, including in mfderiv.
  change tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (halfSpaceEquiv z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) halfSpaceEquiv z v) = _
  simpa only [Complex.equivRealProdL2_apply] using differential_halfSpaceEquiv z v

open scoped MatrixGroups

/-- The Poincaré metric on the upper half-plane has constant sectional curvature $`-1`. -/
theorem hasConstantSectionalCurvature :
    (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1) :=
  (upperHalfSpaceIsometry.hasConstantSectionalCurvature_iff (-1)).mp
    UpperHalfSpace.hasConstantSectionalCurvature

/-- The Riemann curvature tensor of the Poincaré metric on $`\mathbb{H}` is the constant-curvature
tensor with parameter $`-1`. -/
@[simp]
theorem _root_.UpperHalfPlane.curvatureTensor_eq (z : ℍ)
    (u v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).curvatureTensor z u v w =
      (-1 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) :=
  (hasConstantSectionalCurvature.hasSectionalCurvatureAt z).curvatureTensor_eq_smul_inner_sub
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ℂ)) u v w

/-- The Poincaré metric on $`\mathbb{H}` packaged as a complete smooth metric of constant curvature
$`-1`. -/
def hyperbolicMetric : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := ℍ) where
  metric := poincareRiemannianMetric
  complete := completeSpace_of_riemannianMetric
  curvature :=
    (ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff_of_riemannianBundle_eq rfl (-1)).2
      _root_.UpperHalfPlane.curvatureTensor_eq

/-- The underlying smooth metric of {name}`TauCeti.UpperHalfPlane.hyperbolicMetric` is
{name}`poincareRiemannianMetric`. -/
@[simp]
theorem hyperbolicMetric_metric : hyperbolicMetric.metric = poincareRiemannianMetric := (rfl)

/-- The complex upper half-plane with its real smooth manifold structure admits a complete
hyperbolic metric. -/
theorem isHyperbolic : IsHyperbolic (I := 𝓘(ℝ, ℂ)) (M := ℍ) :=
  TauCeti.isHyperbolic_iff.mpr ⟨hyperbolicMetric⟩

/-! ### Transported matrix-group actions on {lean}`UpperHalfSpace ℝ` -/

/-- The group homomorphism from $`\operatorname{GL}(2, \mathbb{R})` into the Riemannian isometry
group of {lean}`UpperHalfSpace ℝ`, obtained by conjugating {name}`glToIsom` along
{name}`upperHalfSpaceIsometry`. -/
def glToUpperHalfSpaceIsom :
    GL (Fin 2) ℝ →* Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) :=
  upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp glToIsom

/-- {name}`glToUpperHalfSpaceIsom` is {name}`glToIsom` conjugated by
{lean}`upperHalfSpaceIsometry.isomCongr`. -/
theorem glToUpperHalfSpaceIsom_def :
    glToUpperHalfSpaceIsom = upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp glToIsom := (rfl)

/-- Pointwise formula for {name}`glToUpperHalfSpaceIsom` on {lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem glToUpperHalfSpaceIsom_apply (g : GL (Fin 2) ℝ) (p : UpperHalfSpace ℝ) :
    glToUpperHalfSpaceIsom g p = upperHalfSpaceIsometry (g • upperHalfSpaceIsometry.symm p) := by
  simp [glToUpperHalfSpaceIsom_def]

/-- Pointwise formula for the inverse of {lean}`glToUpperHalfSpaceIsom g` on
{lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem glToUpperHalfSpaceIsom_symm_apply (g : GL (Fin 2) ℝ) (p : UpperHalfSpace ℝ) :
    (glToUpperHalfSpaceIsom g).symm p =
      upperHalfSpaceIsometry (g⁻¹ • upperHalfSpaceIsometry.symm p) := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, glToUpperHalfSpaceIsom_apply]

/-- The group homomorphism from $`\operatorname{PGL}(2, \mathbb{R})` into the Riemannian isometry
group of {lean}`UpperHalfSpace ℝ`, obtained by conjugating {name}`pglToIsom` along
{name}`upperHalfSpaceIsometry`. -/
def pglToUpperHalfSpaceIsom :
    PGL(2, ℝ) →* Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) :=
  upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp pglToIsom

/-- {name}`pglToUpperHalfSpaceIsom` is {name}`pglToIsom` conjugated by
{lean}`upperHalfSpaceIsometry.isomCongr`. -/
theorem pglToUpperHalfSpaceIsom_def :
    pglToUpperHalfSpaceIsom = upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp pglToIsom := (rfl)

/-- Pointwise formula for {name}`pglToUpperHalfSpaceIsom` on {lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem pglToUpperHalfSpaceIsom_apply (q : PGL(2, ℝ)) (p : UpperHalfSpace ℝ) :
    pglToUpperHalfSpaceIsom q p = upperHalfSpaceIsometry (q • upperHalfSpaceIsometry.symm p) := by
  simp [pglToUpperHalfSpaceIsom_def]

/-- Pointwise formula for the inverse of {lean}`pglToUpperHalfSpaceIsom q` on
{lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem pglToUpperHalfSpaceIsom_symm_apply (q : PGL(2, ℝ)) (p : UpperHalfSpace ℝ) :
    (pglToUpperHalfSpaceIsom q).symm p =
      upperHalfSpaceIsometry (q⁻¹ • upperHalfSpaceIsometry.symm p) := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, pglToUpperHalfSpaceIsom_apply]

/-- {name}`pglToUpperHalfSpaceIsom` extends {name}`glToUpperHalfSpaceIsom` along the quotient
homomorphism from $`\operatorname{GL}(2, \mathbb{R})` to $`\operatorname{PGL}(2, \mathbb{R})`. -/
@[simp]
theorem pglToUpperHalfSpaceIsom_mk (g : GL (Fin 2) ℝ) :
    pglToUpperHalfSpaceIsom (Matrix.ProjGenLinGroup.mk g) = glToUpperHalfSpaceIsom g := by
  simp [pglToUpperHalfSpaceIsom_def, glToUpperHalfSpaceIsom_def]

/-- $`\operatorname{PGL}(2, \mathbb{R})` embeds faithfully into the Riemannian isometry group of
{lean}`UpperHalfSpace ℝ`. -/
theorem pglToUpperHalfSpaceIsom_injective : Function.Injective pglToUpperHalfSpaceIsom :=
  upperHalfSpaceIsometry.isomCongr.injective.comp pglToIsom_injective

/-- The group homomorphism from $`\operatorname{SL}(2, R)` into the Riemannian isometry group of
{lean}`UpperHalfSpace ℝ`, obtained by conjugating {name}`slToIsom` along
{name}`upperHalfSpaceIsometry`. -/
def slToUpperHalfSpaceIsom {R : Type*} [CommRing R] [Algebra R ℝ] :
    SL(2, R) →* Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) :=
  upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp slToIsom

/-- {name}`slToUpperHalfSpaceIsom` is {name}`slToIsom` conjugated by
{lean}`upperHalfSpaceIsometry.isomCongr`. -/
theorem slToUpperHalfSpaceIsom_def {R : Type*} [CommRing R] [Algebra R ℝ] :
    slToUpperHalfSpaceIsom (R := R) =
      upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp slToIsom := (rfl)

/-- Pointwise formula for {name}`slToUpperHalfSpaceIsom` on {lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem slToUpperHalfSpaceIsom_apply {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : SL(2, R)) (p : UpperHalfSpace ℝ) :
    slToUpperHalfSpaceIsom g p = upperHalfSpaceIsometry (g • upperHalfSpaceIsometry.symm p) := by
  simp [slToUpperHalfSpaceIsom_def]

/-- Pointwise formula for the inverse of {lean}`slToUpperHalfSpaceIsom g` on
{lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem slToUpperHalfSpaceIsom_symm_apply {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : SL(2, R)) (p : UpperHalfSpace ℝ) :
    (slToUpperHalfSpaceIsom g).symm p =
      upperHalfSpaceIsometry (g⁻¹ • upperHalfSpaceIsometry.symm p) := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, slToUpperHalfSpaceIsom_apply]

/-- Restricting {name}`glToUpperHalfSpaceIsom` along $`\operatorname{mapGL}(\mathbb{R})` gives
{name}`slToUpperHalfSpaceIsom`. -/
@[simp]
theorem glToUpperHalfSpaceIsom_mapGL {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) :
    glToUpperHalfSpaceIsom (Matrix.SpecialLinearGroup.mapGL ℝ g) = slToUpperHalfSpaceIsom g := by
  simp [glToUpperHalfSpaceIsom_def, slToUpperHalfSpaceIsom_def]

/-- The group homomorphism from $`\operatorname{PSL}(2, R)` into the Riemannian isometry group of
{lean}`UpperHalfSpace ℝ`, obtained by conjugating {name}`pslToIsom` along
{name}`upperHalfSpaceIsometry`. -/
def pslToUpperHalfSpaceIsom {R : Type*} [CommRing R] [Algebra R ℝ] :
    PSL(2, R) →* Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) :=
  upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp pslToIsom

/-- {name}`pslToUpperHalfSpaceIsom` is {name}`pslToIsom` conjugated by
{lean}`upperHalfSpaceIsometry.isomCongr`. -/
theorem pslToUpperHalfSpaceIsom_def {R : Type*} [CommRing R] [Algebra R ℝ] :
    pslToUpperHalfSpaceIsom (R := R) =
      upperHalfSpaceIsometry.isomCongr.toMonoidHom.comp pslToIsom := (rfl)

/-- Pointwise formula for {name}`pslToUpperHalfSpaceIsom` on {lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem pslToUpperHalfSpaceIsom_apply {R : Type*} [CommRing R] [Algebra R ℝ]
    (q : PSL(2, R)) (p : UpperHalfSpace ℝ) :
    pslToUpperHalfSpaceIsom q p = upperHalfSpaceIsometry (q • upperHalfSpaceIsometry.symm p) := by
  simp [pslToUpperHalfSpaceIsom_def]

/-- Pointwise formula for the inverse of {lean}`pslToUpperHalfSpaceIsom q` on
{lean}`UpperHalfSpace ℝ`. -/
@[simp]
theorem pslToUpperHalfSpaceIsom_symm_apply {R : Type*} [CommRing R] [Algebra R ℝ]
    (q : PSL(2, R)) (p : UpperHalfSpace ℝ) :
    (pslToUpperHalfSpaceIsom q).symm p =
      upperHalfSpaceIsometry (q⁻¹ • upperHalfSpaceIsometry.symm p) := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, pslToUpperHalfSpaceIsom_apply]

/-- {name}`pslToUpperHalfSpaceIsom` sends the class of $`g : \operatorname{SL}(2, R)` to
{lean}`slToUpperHalfSpaceIsom g`. -/
@[simp]
theorem pslToUpperHalfSpaceIsom_mk {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) :
    pslToUpperHalfSpaceIsom (g : PSL(2, R)) = slToUpperHalfSpaceIsom g := by
  simp [pslToUpperHalfSpaceIsom_def, slToUpperHalfSpaceIsom_def]

/-- Restricting {name}`pglToUpperHalfSpaceIsom` along the canonical inclusion
{lean}`(Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℝ) →* PGL(2, ℝ))` gives
{name}`pslToUpperHalfSpaceIsom`. -/
@[simp]
theorem pglToUpperHalfSpaceIsom_toPGL (q : PSL(2, ℝ)) :
    pglToUpperHalfSpaceIsom (Matrix.ProjectiveSpecialLinearGroup.toPGL q) =
      pslToUpperHalfSpaceIsom q := by
  simp [pglToUpperHalfSpaceIsom_def, pslToUpperHalfSpaceIsom_def, ← pglToIsom_toPGL]

/-- Whenever $`\operatorname{PSL}(2, R)` acts faithfully on $`\mathbb{H}`,
{name}`pslToUpperHalfSpaceIsom` is injective. -/
theorem pslToUpperHalfSpaceIsom_injective {R : Type*} [CommRing R] [Algebra R ℝ]
    [FaithfulSMul PSL(2, R) ℍ] : Function.Injective (pslToUpperHalfSpaceIsom (R := R)) :=
  upperHalfSpaceIsometry.isomCongr.injective.comp pslToIsom_injective

/-! ### Metric comparison between $`\mathbb{H}` and {lean}`UpperHalfSpace ℝ` -/

/-- The Riemannian extended distance on {lean}`UpperHalfSpace ℝ` equals Mathlib's {name}`edist`
pulled back along {lean}`upperHalfSpaceIsometry.symm`. -/
theorem riemannianEDist_eq_edist_upperHalfSpaceIsometry_symm (p q : UpperHalfSpace ℝ) :
    Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) p q =
      edist (upperHalfSpaceIsometry.symm p) (upperHalfSpaceIsometry.symm q) :=
  (upperHalfSpaceIsometry.symm.riemannianEDist_eq p q).symm.trans
    (_root_.UpperHalfPlane.riemannianEDist_eq_edist _ _)

/-- Equipping {lean}`UpperHalfSpace ℝ` with its Riemannian metric-space structure
{name}`TauCeti.MetricSpace.ofRiemannianMetric`, the coordinate identification
{name}`upperHalfSpaceIsometry` is an isometric equivalence
$`\mathbb{H} \simeq_{i} \operatorname{UpperHalfSpace}(\mathbb{R})` with Mathlib's hyperbolic metric
on $`\mathbb{H}`. -/
def upperHalfSpaceIsometryEquiv :
    letI : MetricSpace (UpperHalfSpace ℝ) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
    ℍ ≃ᵢ UpperHalfSpace ℝ :=
  letI : MetricSpace (UpperHalfSpace ℝ) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
  (upperHalfSpaceIsometry : ℍ ≃ᵢ UpperHalfSpace ℝ)

/-- {name}`upperHalfSpaceIsometryEquiv` has the same forward map as {name}`upperHalfSpaceIsometry`.
-/
@[simp]
theorem _root_.UpperHalfPlane.upperHalfSpaceIsometryEquiv_apply (z : ℍ) :
    (letI : MetricSpace (UpperHalfSpace ℝ) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
    upperHalfSpaceIsometryEquiv z) = upperHalfSpaceIsometry z := by
  let _ : MetricSpace (UpperHalfSpace ℝ) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
  rw [upperHalfSpaceIsometryEquiv, IsometryClass.coe_coe]

/-- The inverse ({name}`IsometryEquiv.symm`) of {name}`upperHalfSpaceIsometryEquiv` has the same map
as {lean}`upperHalfSpaceIsometry.symm`. -/
@[simp]
theorem upperHalfSpaceIsometryEquiv_symm_apply (p : UpperHalfSpace ℝ) :
    (letI : MetricSpace (UpperHalfSpace ℝ) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
    upperHalfSpaceIsometryEquiv.symm p) = upperHalfSpaceIsometry.symm p := by
  let _ : MetricSpace (UpperHalfSpace ℝ) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
  rw [upperHalfSpaceIsometryEquiv, ← RiemannianIsometry.toIsometryEquiv_symm,
    IsometryClass.coe_coe]

end TauCeti.UpperHalfPlane
