/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere.RiemannSphere
public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a pseudoholomorphic sphere is the area of its class

Let $`X` be a compact boundaryless manifold with a closed two-form $`\mathit{form}` and an almost
complex structure $`J`, and let {forward_lean}`u : OnePoint ℂ → X` be a smooth map of the Riemann
sphere which is pseudoholomorphic for the complex structure of the sphere and $`J`. By the energy
identity its energy is its symplectic area $`\int_{S^2} u^* \mathit{form}`
({name}`TauCeti.SmoothTwoForm.energy_eq_integralTopForm_mpullback`), and the area of a map of the
Riemann sphere is the integral of $`\mathit{form}` over its class $`u_*[S^2]` in
$`\pi_2(X, u \infty)` ({name}`TauCeti.integralTopForm_mpullback_eq_sphereIntegral`). So the energy
of a pseudoholomorphic sphere depends only on its class
({forward}`TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`): it is the symplectic area $`\omega(A)`
of the class $`A = u_*[S^2]`, and by
{name}`TauCeti.integralTopForm_mpullback_eq_apply_singularHomologyFunctor_map` it is the value on
the homology class of $`u` of any homological period of $`\mathit{form}`. This is what makes the
energy of pseudoholomorphic spheres in a fixed class uniformly bounded, the input to Gromov
compactness.

When $`\mathit{form}` tames $`J`, the energy is nonnegative and vanishes only for constant maps, so
the same holds for the area of the class of a pseudoholomorphic sphere
({forward}`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`,
{forward}`TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`): a class containing a nonconstant
pseudoholomorphic sphere has positive area. In particular, if $`\mathit{form}` integrates to zero
over every sphere, every pseudoholomorphic sphere is constant.

The area of a sphere is computed in the affine coordinate $`z = x + iy` of the Riemann sphere, whose
complement $`\{\infty\}` is a null set: the density $`\mathit{form}(\partial_x u, \partial_y u)` of
$`u^* \mathit{form}` there is integrable over the plane
({forward}`TauCeti.SmoothTwoForm.integrable_eval₂_mfderiv_coe`), and its planar integral is the area
$`\int_{S^2} u^* \mathit{form}`
({forward}`TauCeti.SmoothTwoForm.integralTopForm_mpullback_eq_integral_eval₂`), for any two-form on
any manifold. For a closed two-form on a compact manifold it is therefore the area of the class
$`u_*[S^2]` ({forward}`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂`), and, read in the
real coordinates {name}`Complex.equivRealProdCLM`, the integral over $`\mathbb{R} \times \mathbb{R}`
of the area density $`\mathit{form}(\partial_s w, \partial_t w)` of the plane $`w` that $`u`
restricts to, which is integrable
({forward}`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq`,
{forward}`TauCeti.SmoothTwoForm.integrable_eval₂_mfderiv_of_forall_eq`). This is how the area of the
class of a sphere is read off from a plane, such as a bubble of Gromov compactness, which the sphere
extends.

Precomposing a smooth sphere $`v` with a smooth map $`f` of the Riemann sphere to itself multiplies
its area by the mapping degree of $`f`
({forward}`TauCeti.SmoothTwoForm.sphereIntegral_comp_eq_degree_mul`), by the degree formula
$`\int f^* \beta = \deg(f) \int \beta` applied to $`\beta = v^* \mathit{form}`. For a holomorphic
$`f` the degree is the number of preimages of a point counted with multiplicities
({name}`MDifferentiable.degree_reindex_complexManifoldOrientation_of_ne`).

Let $`a` bound from below the areas of the nonconstant pseudoholomorphic spheres, for instance
$`a = \sigma(A)` for a class $`A` of minimal area among the classes of nonconstant $`J`-spheres. Two
nonconstant spheres of a finite family have total area at least $`2 a`, so if the areas of finitely
many pseudoholomorphic spheres add up to less than $`2 a`, at most one of them is not constant, and
then its area is the total area ({forward}`TauCeti.sphereIntegral_eq_sum_of_sum_sphereIntegral_lt`);
if moreover the total area is positive, exactly one is not constant
({forward}`TauCeti.existsUnique_not_forall_eq_of_sum_sphereIntegral_lt`). More generally, for
spheres pseudoholomorphic for possibly different tame structures, $`a` times the number of
nonconstant spheres is at most the total area ({forward}`TauCeti.mul_ncard_le_sum_sphereIntegral`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`: the energy of a pseudoholomorphic
  sphere is the integral of $`\mathit{form}` over its class in $`\pi_2`.
* {forward}`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`,
  {forward}`TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`: for a taming form the class of
  a pseudoholomorphic sphere has nonnegative area, zero exactly when the sphere is constant.
* {forward}`TauCeti.SmoothTwoForm.integralTopForm_mpullback_eq_integral_eval₂`,
  {forward}`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂`: the area of a sphere, and of
  its class, is the planar integral of its area density in the affine coordinate.
* {forward}`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq`,
  {forward}`TauCeti.SmoothTwoForm.integrable_eval₂_mfderiv_of_forall_eq`: the area of the class of a
  smooth sphere is the planar integral over $`\mathbb{R} \times \mathbb{R}` of the area density of
  its plane chart, which is integrable.
* {forward}`TauCeti.SmoothTwoForm.sphereIntegral_comp_eq_degree_mul`: the area of $`v \circ f` is
  the degree of $`f` times the area of $`v`.
* {forward}`TauCeti.SmoothTwoForm.sphereIntegral_comp_eq_degree_mul_of_mdifferentiable`: for a
  holomorphic $`f`, the same with the analytic degree of $`f`.
* {forward}`TauCeti.sphereIntegral_eq_sum_of_sum_sphereIntegral_lt`,
  {forward}`TauCeti.existsUnique_not_forall_eq_of_sum_sphereIntegral_lt`: in a family of
  pseudoholomorphic spheres of total area in $`(0, 2 a)`, exactly one sphere is not constant, and it
  carries all the area.
* {forward}`TauCeti.mul_ncard_le_sum_sphereIntegral`: $`a` times the number of nonconstant spheres
  of a family is at most its total area.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (Lemma 2.2.1: the energy of a pseudoholomorphic
  sphere is the symplectic area of its homology class).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X] [T2Space X]
  {form : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} {u : OnePoint ℂ → X}

/-- *The energy of a pseudoholomorphic sphere is the area of its class.* For a closed two-form
{lean}`form` on a compact boundaryless manifold {lean}`X` and a smooth map
{lean}`u : OnePoint ℂ → X`, pseudoholomorphic for the complex structure of the Riemann sphere and an
almost complex structure {lean}`J` on {lean}`X`, the energy of {lean}`u` is the integral of
{lean}`form` over the class $`u_*[S^2] \in \pi_2(X, u(\infty))` of the image of the standard sphere
{name}`TauCeti.riemannSphereSquare`. -/
theorem energy_eq_sphereIntegral (hform : form.IsClosed) (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u) :
    form.energy J (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) u =
      sphereIntegral form.val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  (energy_eq_integralTopForm_mpullback hhol.isPseudoholomorphicAt).trans
    (integralTopForm_mpullback_eq_sphereIntegral hform hu)

/-- *Pseudoholomorphic spheres have classes of nonnegative area.* If a closed two-form {lean}`form`
on a compact boundaryless manifold tames {lean}`J`, the integral of {lean}`form` over the class
$`u_*[S^2] \in \pi_2(X, u(\infty))` of a smooth pseudoholomorphic map {lean}`u : OnePoint ℂ → X` is
nonnegative.
-/
theorem Tames.sphereIntegral_nonneg (htame : form.Tames J) (hform : form.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u) :
    0 ≤ sphereIntegral form.val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  energy_eq_sphereIntegral hform hu hhol ▸ htame.energy_nonneg
    (SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)

/-- *Pseudoholomorphic spheres of zero area are constant.* If a closed two-form {lean}`form` on a
compact boundaryless manifold tames {lean}`J`, the integral of {lean}`form` over the class
$`u_*[S^2] \in \pi_2(X, u(\infty))` of a smooth pseudoholomorphic map {lean}`u : OnePoint ℂ → X`
vanishes exactly when {lean}`u` is constant. -/
theorem Tames.sphereIntegral_eq_zero_iff (htame : form.Tames J) (hform : form.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u) :
    sphereIntegral form.val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = 0 ↔
      ∀ z z', u z = u z' := by
  have ho :=
    SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold
      (N := OnePoint ℂ) ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)
  rw [← energy_eq_sphereIntegral hform hu hhol]
  refine ⟨htame.apply_eq_of_energy_eq_zero ho (hu.of_le (by simp)), fun h ↦ ?_⟩
  refine (htame.energy_eq_zero_iff ho (hu.of_le (by simp))).2 fun z ↦ ?_
  rw [show u = fun _ ↦ u OnePoint.infty from funext fun z' ↦ h z' OnePoint.infty]
  exact mfderiv_const

/-- *The area of a sphere precomposed with a map of degree $`d` is $`d` times its area.* For a
closed two-form {lean}`form` on a compact boundaryless manifold, a smooth map
{lean}`v : OnePoint ℂ → X` and a smooth map {lean}`f` of the Riemann sphere to itself, the integral
of {lean}`form` over the class of $`v \circ f` is the mapping degree of {lean}`f`, for the
orientation of the complex structure, times its integral over the class of {lean}`v`. -/
theorem sphereIntegral_comp_eq_degree_mul (hform : form.IsClosed) {v : OnePoint ℂ → X}
    (hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v) {f : OnePoint ℂ → OnePoint ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    sphereIntegral form.val ((v ∘ f) OnePoint.infty)
        (HomotopyGroup.map ⟨v ∘ f, (hv.comp hf).continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) f *
      sphereIntegral form.val (v OnePoint.infty)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  rw [← integralTopForm_mpullback_eq_sphereIntegral hform (hv.comp hf),
    ← integralTopForm_mpullback_eq_sphereIntegral hform hv, ← SmoothForm.coe_mpullback,
    ← SmoothForm.coe_mpullback]
  exact integralTopForm_mpullback_comp_eq_degree_mul _ _ hf hf.continuous.isProperMap hv form

/-- *The area of a sphere precomposed with a holomorphic map of degree $`d` is $`d` times its area.*
For a closed two-form {lean}`form` on a compact boundaryless manifold, a smooth map
{lean}`v : OnePoint ℂ → X` and a holomorphic map {lean}`f` of the Riemann sphere to itself, the
integral of {lean}`form` over the class of $`v \circ f` is the analytic degree of {lean}`f` times
its integral over the class of {lean}`v`. For a constant {lean}`f` both sides are $`0`. -/
theorem sphereIntegral_comp_eq_degree_mul_of_mdifferentiable (hform : form.IsClosed)
    {v : OnePoint ℂ → X} (hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v) {f : OnePoint ℂ → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    sphereIntegral form.val ((v ∘ f) OnePoint.infty)
        (HomotopyGroup.map ⟨v ∘ f, hv.continuous.comp hf.continuous⟩ rfl
          ⟦riemannSphereSquare⟧) =
      (RiemannSurface.degree f : ℝ) * sphereIntegral form.val (v OnePoint.infty)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  rw [sphereIntegral_comp_eq_degree_mul hform hv hf.contMDiff_real]
  by_cases hc : ∀ x x', f x = f x'
  · -- A constant map has degree `0`, both as a map of oriented manifolds and analytically.
    have h0 : RiemannSurface.degree f = 0 := by
      rw [show f = fun _ ↦ f OnePoint.infty from funext fun x ↦ hc x _,
        RiemannSurface.degree_const]
    rw [degree_eq_zero_of_forall_eq (by simp) hc, h0, Int.cast_zero, Nat.cast_zero]
  · push Not at hc
    rw [hf.degree_reindex_complexManifoldOrientation_of_ne hc, Int.cast_natCast]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace X] [T2Space X] in
/-- In the affine coordinate {lean}`z` of the Riemann sphere, the pullback $`u^* \mathit{form}` of a
two-form along a smooth map {lean}`u : OnePoint ℂ → X` takes the value
$`\mathit{form}(\partial_x u, \partial_y u)` on the tangent vectors {forward_lean}`![1, i]`. -/
private theorem mpullback_apply_coe_one_I (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) (z : ℂ) :
    (SmoothForm.mpullback u hu form).val (z : OnePoint ℂ) ![(1 : ℂ), Complex.I] =
      form.eval₂ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ)) := by
  simp only [SmoothForm.coe_mpullback, mpullback_apply, SmoothBundleForm.eval₂_apply]
  congr 1
  funext i
  fin_cases i <;> simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace X] [T2Space X] in
/-- The pullback of a two-form along a smooth map of the Riemann sphere is an integrable top
form. -/
private theorem integrableTopForm_mpullback (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) :
    IntegrableTopForm (SmoothForm.mpullback u hu form).val :=
  (SmoothForm.mpullback u hu form).isSmoothForm.integrableTopForm
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
    Complex.basisOneI

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace X] [T2Space X] in
/-- *The area density of a sphere in the affine coordinate is integrable.* For a two-form
{lean}`form` on a manifold {lean}`X` and a smooth map {lean}`u : OnePoint ℂ → X`, the density
$`z \mapsto \mathit{form}(\partial_x u, \partial_y u)` of $`u^* \mathit{form}` in the affine
coordinate $`z = x + iy` of the Riemann sphere is integrable over the plane. -/
theorem integrable_eval₂_mfderiv_coe (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) :
    MeasureTheory.Integrable fun z : ℂ ↦
      form.eval₂ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ)) := by
  simpa only [mpullback_apply_coe_one_I hu] using
    OnePoint.integrable_apply_coe (integrableTopForm_mpullback (form := form) hu)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace X] [T2Space X] in
/-- *The area of a sphere in the affine coordinate.* For a two-form {lean}`form` on a manifold
{lean}`X` and a smooth map {lean}`u : OnePoint ℂ → X`, the integral of $`u^* \mathit{form}` over the
Riemann sphere, with the orientation of its complex structure, is the planar integral of its density
$`\mathit{form}(\partial_x u, \partial_y u)` in the affine coordinate $`z = x + iy`. -/
theorem integralTopForm_mpullback_eq_integral_eval₂ (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) :
    integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (mpullback 𝓘(ℝ, ℂ) I u form.val) =
      ∫ z : ℂ, form.eval₂ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ)) := by
  rw [← SmoothForm.coe_mpullback u hu form,
    OnePoint.integralTopForm_eq_integral_apply_coe (integrableTopForm_mpullback hu)]
  simp only [mpullback_apply_coe_one_I hu]

/-- *The area of the class of a sphere is the planar integral of its area density.* For a closed
two-form {lean}`form` on a compact boundaryless manifold {lean}`X` and a smooth map
{lean}`u : OnePoint ℂ → X`, the integral of {lean}`form` over the class
$`u_*[S^2] \in \pi_2(X, u(\infty))` is the integral over the plane of the density
$`\mathit{form}(\partial_x u, \partial_y u)` of {lean}`u` in the affine coordinate $`z = x + iy` of
the Riemann sphere. -/
theorem sphereIntegral_eq_integral_eval₂ (hform : form.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) :
    sphereIntegral form.val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      ∫ z : ℂ, form.eval₂ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ)) :=
  (integralTopForm_mpullback_eq_sphereIntegral hform hu).symm.trans
    (integralTopForm_mpullback_eq_integral_eval₂ hu)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace X] [T2Space X] in
/-- The area density $`\mathit{form}(\partial_s w, \partial_t w)` of the plane {lean}`w` that a
smooth sphere {lean}`u` restricts to is, at {lean}`y`, the area density
$`\mathit{form}(\partial_x u, \partial_y u)` of {lean}`u` in the affine coordinate at the point
$`y_1 + i y_2`. -/
private theorem eval₂_mfderiv_eq_of_forall_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {w : ℝ × ℝ → X}
    (huw : ∀ z : ℂ, u z = w (Complex.equivRealProdCLM z)) (y : ℝ × ℝ) :
    form.eval₂ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) =
      form.eval₂ (u (Complex.measurableEquivRealProd.symm y))
        (mfderiv 𝓘(ℝ, ℂ) I u (Complex.measurableEquivRealProd.symm y) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I u (Complex.measurableEquivRealProd.symm y) (Complex.I : ℂ)) := by
  -- On the plane `w` is `u` after the inclusion `y ↦ s + it` of the affine chart, whose derivative
  -- is the identification `ℝ × ℝ ≃ ℂ`: it carries `∂ₛ` and `∂ₜ` to `1` and `i`.
  have hw : w = u ∘ fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ) :=
    funext fun y ↦ by simp [huw]
  have hdw : mfderiv 𝓘(ℝ, ℝ × ℝ) I w y =
      (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm y)).comp
        (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) := by
    rw [hw, ← OnePoint.mfderiv_coe_comp_equivRealProdCLM_symm]
    exact mfderiv_comp y ((hu _).mdifferentiableAt (by simp))
      ((OnePoint.hasMFDerivAt_coe _).comp y
        (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt).mdifferentiableAt
  have hd (a : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I w y a =
      mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm y) (Complex.equivRealProdCLM.symm a) :=
    congrArg (fun L ↦ L a) hdw
  have hwy : w y = u (Complex.equivRealProdCLM.symm y) := by
    rw [huw, ContinuousLinearEquiv.apply_symm_apply]
  have hy : (Complex.measurableEquivRealProd.symm y : ℂ) = Complex.equivRealProdCLM.symm y := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  rw [hy, hd, hd, equivRealProdCLM_symm_stdComplexLineReal,
    equivRealProdCLM_symm_stdComplexLineImag, hwy]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace X] [T2Space X] in
/-- *The area density of a sphere read on the plane is integrable.* For a two-form {lean}`form` on a
manifold {lean}`X` and a smooth map {lean}`u : OnePoint ℂ → X` of the Riemann sphere which on the
plane is a map $`w : \mathbb{R} \times \mathbb{R} \to X` read in the real coordinates
{name}`Complex.equivRealProdCLM`, the area density $`\mathit{form}(\partial_s w, \partial_t w)` of
{lean}`w` is integrable over $`\mathbb{R} \times \mathbb{R}`. -/
theorem integrable_eval₂_mfderiv_of_forall_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {w : ℝ × ℝ → X}
    (huw : ∀ z : ℂ, u z = w (Complex.equivRealProdCLM z)) :
    MeasureTheory.Integrable fun y ↦ form.eval₂ (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) := by
  simp_rw [eval₂_mfderiv_eq_of_forall_eq hu huw]
  exact ((Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).2 (integrable_eval₂_mfderiv_coe hu)

/-- *The area of the class of a sphere, read on the plane.* Let {lean}`form` be a closed two-form on
a compact boundaryless Hausdorff manifold {lean}`X`, and let {lean}`u : OnePoint ℂ → X` be a smooth
map of the Riemann sphere which on the plane is a map $`w : \mathbb{R} \times \mathbb{R} \to X` read
in the real coordinates {name}`Complex.equivRealProdCLM`. Then the integral of {lean}`form` over the
class $`u_*[S^2] \in \pi_2(X, u(\infty))` is the integral over $`\mathbb{R} \times \mathbb{R}` of
the area density $`\mathit{form}(\partial_s w, \partial_t w)` of {lean}`w`. -/
theorem sphereIntegral_eq_integral_eval₂_of_forall_eq (hform : form.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {w : ℝ × ℝ → X}
    (huw : ∀ z : ℂ, u z = w (Complex.equivRealProdCLM z)) :
    sphereIntegral form.val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      ∫ y, form.eval₂ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) := by
  simp_rw [eval₂_mfderiv_eq_of_forall_eq hu huw]
  exact (sphereIntegral_eq_integral_eval₂ hform hu).trans
    ((Complex.volume_preserving_equiv_real_prod.symm).integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding _).symm

end SmoothTwoForm

/-! ### Families of spheres of total area less than twice a minimal area -/

section Family

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X] [T2Space X]
  {σ : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} {a : ℝ}
  {ι : Type*} [Fintype ι] {u : ι → OnePoint ℂ → X} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ (u i))
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    J (u i))
  (htame : σ.Tames J) (hσ : σ.IsClosed)
  (ha : ∀ (w : OnePoint ℂ → X) (hw : ContMDiff 𝓘(ℝ, ℂ) I ∞ w),
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J w →
      (¬ ∀ z z', w z = w z') →
        a ≤ sphereIntegral σ.val (w OnePoint.infty)
          (HomotopyGroup.map ⟨w, hw.continuous⟩ rfl ⟦riemannSphereSquare⟧))
  (hlt : ∑ i, sphereIntegral σ.val (u i OnePoint.infty)
    (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) < 2 * a)
include hhol htame hσ ha hlt

/-- In a family of pseudoholomorphic spheres of total area less than $`2 a`, if {lean}`u i` is not
constant, every other sphere has area zero. -/
private theorem sphereIntegral_eq_zero_of_sum_sphereIntegral_lt {i : ι}
    (hi : ¬ ∀ z z', u i z = u i z') {j : ι} (hji : j ≠ i) :
    sphereIntegral σ.val (u j OnePoint.infty)
      (HomotopyGroup.map ⟨u j, (hu j).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 0 := by
  classical
  have h0 (k : ι) := htame.sphereIntegral_nonneg hσ (hu k) (hhol k)
  refine (htame.sphereIntegral_eq_zero_iff hσ (hu j) (hhol j)).2 (not_not.1 fun hj ↦ ?_)
  -- Two nonconstant spheres `u i` and `u j` already have total area at least `2 a`.
  have hpair : sphereIntegral σ.val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) +
      sphereIntegral σ.val (u j OnePoint.infty)
        (HomotopyGroup.map ⟨u j, (hu j).continuous⟩ rfl ⟦riemannSphereSquare⟧) ≤
      ∑ k, sphereIntegral σ.val (u k OnePoint.infty)
        (HomotopyGroup.map ⟨u k, (hu k).continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (Finset.subset_univ _)
      fun k _ _ ↦ h0 k
    rwa [Finset.sum_pair hji.symm] at h
  linarith [ha _ (hu i) (hhol i) hi, ha _ (hu j) (hhol j) hj]

/-- *A nonconstant sphere of a family of total area less than $`2 a` carries all the area.* Let
{lean}`a` bound from below the areas of the nonconstant pseudoholomorphic spheres for an almost
complex structure {lean}`J` tamed by a closed two-form {lean}`σ`. If the areas of finitely many
smooth pseudoholomorphic spheres {lean}`u i` add up to less than $`2 a`, then a nonconstant
{lean}`u i` has area the total area: the other spheres are constant. -/
theorem sphereIntegral_eq_sum_of_sum_sphereIntegral_lt {i : ι}
    (hi : ¬ ∀ z z', u i z = u i z') :
    sphereIntegral σ.val (u i OnePoint.infty)
        (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      ∑ j, sphereIntegral σ.val (u j OnePoint.infty)
        (HomotopyGroup.map ⟨u j, (hu j).continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ hji ↦
    sphereIntegral_eq_zero_of_sum_sphereIntegral_lt hu hhol htame hσ ha hlt hi hji).symm

/-- *Exactly one sphere of a family of total area in $`(0, 2 a)` is not constant.* Let {lean}`a`
bound from below the areas of the nonconstant pseudoholomorphic spheres for an almost complex
structure {lean}`J` tamed by a closed two-form {lean}`σ`. If the areas of finitely many smooth
pseudoholomorphic spheres $`u(i)` add up to a positive number less than $`2 a`, as for the
components of a genus-zero stable map in a class of minimal area {lean}`a`, then exactly one $`u(i)`
is not constant. -/
theorem existsUnique_not_forall_eq_of_sum_sphereIntegral_lt
    (hpos : 0 < ∑ i, sphereIntegral σ.val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧)) :
    ∃! i, ¬ ∀ z z', u i z = u i z' := by
  -- Some sphere has nonzero area, so it is not constant.
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hnc : ¬ ∀ z z', u i z = u i z' :=
    fun h ↦ hi ((htame.sphereIntegral_eq_zero_iff hσ (hu i) (hhol i)).2 h)
  refine ⟨i, hnc, fun j hj ↦ not_not.1 fun hji ↦ hj <|
    (htame.sphereIntegral_eq_zero_iff hσ (hu j) (hhol j)).1
      (sphereIntegral_eq_zero_of_sum_sphereIntegral_lt hu hhol htame hσ ha hlt hnc hji)⟩

end Family

/-! ### Counting the nonconstant spheres of a family -/

section Count

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X] [T2Space X]
  {σ : SmoothTwoForm I X} {ι : Type*} [Fintype ι]

/-- *A lower bound for the areas of nonconstant spheres counts them.* Let $`u(i)` be finitely many
smooth spheres, each pseudoholomorphic for an almost complex structure $`J(i)` tamed by a closed
two-form {lean}`σ`, and let {lean}`a` bound from below the areas of those $`u(i)` which are not
constant, such as the energy threshold of a compact family of structures containing every $`J(i)`.
Then {lean}`a` times the number of nonconstant spheres is at most the total area of the family: the
constant spheres have area zero, and no sphere has negative area. -/
theorem mul_ncard_le_sum_sphereIntegral {J : ι → SmoothAlmostComplexStructure I X}
    {u : ι → OnePoint ℂ → X} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ (u i))
    (hhol : ∀ i,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J i)
        (u i))
    (htame : ∀ i, σ.Tames (J i)) (hσ : σ.IsClosed) {a : ℝ}
    (ha : ∀ i, (¬ ∀ z z', u i z = u i z') →
      a ≤ sphereIntegral σ.val (u i OnePoint.infty)
        (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧)) :
    a * {i | ¬ ∀ z z', u i z = u i z'}.ncard ≤
      ∑ i, sphereIntegral σ.val (u i OnePoint.infty)
        (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, mul_comm, ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum _ _ _ fun i hi ↦ ha i (Finset.mem_filter.1 hi).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
      (htame i).sphereIntegral_nonneg hσ (hu i) (hhol i))

end Count

end TauCeti
