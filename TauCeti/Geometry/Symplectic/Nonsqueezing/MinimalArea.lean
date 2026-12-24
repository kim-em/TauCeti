/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.MinimalArea
public import TauCeti.Geometry.Symplectic.Manifold.Torus.SphericalArea
public import TauCeti.Geometry.Symplectic.Nonsqueezing.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# The class $`[S^2 \times pt]` has minimal area in $`S^2(a) \times T`

Gromov's proof of the nonsqueezing theorem counts pseudoholomorphic spheres in the class
$`A = [S^2 \times pt]` of the product $`S^2(a) \times T` of the Riemann sphere {lean}`OnePoint ℂ`,
with $`a` times its Fubini–Study form $`\omega_{FS}`, and a torus
$`T = \prod_{i \in \iota \oplus \iota} \operatorname{AddCircle}(p(i))` with its standard symplectic
form $`\omega_T`, for an arbitrary almost complex structure $`J` tamed by the product form
$`\sigma = \operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*\omega_T`. The
compactness of the moduli space of these spheres rests on the fact that $`A` has minimal area among
the classes of nonconstant $`J`-spheres.

This file proves that minimality for every $`\sigma`-tame $`J`: a nonconstant smooth
$`J`-holomorphic sphere has area at least $`a`
({forward}`TauCeti.le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm`). Indeed its
area is positive, since $`\sigma` tames $`J`
({name}`TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`), and every positive spherical area
of $`S^2(a) \times T` is at least $`a`, the area of the first factor
({name}`TauCeti.integralTopForm_le_integralTopForm_mpullback_prod_torusSymplecticForm`).

So the results of {module}`TauCeti.Geometry.Symplectic.Manifold.PrestableMap.MinimalArea` apply to
$`S^2(a) \times T` with the bound $`a`. For instance a genus-zero map, pseudoholomorphic on every
component, whose class is the class of a sphere of area $`a`, such as a horizontal sphere
$`z \mapsto (z, t)` of the class $`A`, has exactly one nonconstant component
({forward}`TauCeti.existsUnique_not_forall_eq_of_sphereIntegral_prod_torusSymplecticForm_eq`). This
alone does not exclude constant components or nodes; if moreover the curve carries at most one mark,
its Serre graph is a tree and every constant component carries at least three special points, then
the curve is a single sphere ({name}`TauCeti.subsingleton_of_normalizationClass_eq_of_lt`).

## Main results

* {forward}`TauCeti.le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm`: for a tame
  $`J`, a nonconstant $`J`-sphere in $`S^2(a) \times T` has area at least $`a`.
* {forward}`TauCeti.existsUnique_not_forall_eq_of_sphereIntegral_prod_torusSymplecticForm_eq`: a
  genus-zero $`J`-holomorphic map in a class of area $`a` has exactly one nonconstant component.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A (the nonsqueezing theorem, proved through $`S^2 \times T^{2n-2}`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.3 (the proof of the nonsqueezing theorem).
-/

public section

open HomotopyGroup
open scoped Manifold ContDiff Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

variable {ι : Type} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)] {a : ℝ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
    (OnePoint ℂ × ∀ i, AddCircle (p i))}

/-- *The class $`[S^2 \times pt]` has minimal area in $`S^2(a) \times T`.* Let {lean}`J` be an
almost complex structure on $`S^2(a) \times T` tamed by the product form
$`\sigma = \operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*\omega_T`. A smooth
{lean}`J`-holomorphic sphere $`w \colon \operatorname{OnePoint}(\mathbb{C}) \to S^2(a) \times T`
which is not constant has area at least {lean}`a`: the integral of $`\sigma` over its class
$`w_*[S^2] \in \pi_2` is at least {lean}`a`. -/
theorem le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {w : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i)}
    (hw : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J w)
    (hnc : ¬ ∀ z z', w z = w z') :
    a ≤ sphereIntegral ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).val
      (w OnePoint.infty) (map ⟨w, hw.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  have hσ := isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p
  -- The area is positive, since `σ` tames `J` and `w` is not constant.
  have hpos := (hJ.sphereIntegral_nonneg hσ hw hhol).lt_of_ne
    fun h ↦ hnc ((hJ.sphereIntegral_eq_zero_iff hσ hw hhol).1 h.symm)
  rw [← integralTopForm_mpullback_eq_sphereIntegral hσ hw, ← SmoothForm.coe_mpullback w hw]
    at hpos ⊢
  -- A positive spherical area of `S²(a) × T` is at least the area `a` of the first factor.
  have h := integralTopForm_le_integralTopForm_mpullback_prod_torusSymplecticForm _
    ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)) hw hpos
  rwa [SmoothForm.smul_toRoughForm, integralTopForm_smul, OnePoint.integralTopForm_fubiniStudyForm,
    mul_one] at h

/-- *A genus-zero {lean}`J`-holomorphic map in a class of area {lean}`a` of $`S^2(a) \times T` has
exactly one nonconstant component.* Let $`a > 0`, let {lean}`J` be an almost complex structure on
$`S^2(a) \times T` tamed by
$`\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*\omega_T`, and let {lean}`u` be
a map from the normalization of a nodal curve whose components are Riemann spheres, through
biholomorphisms $`e(i)`, smooth and {lean}`J`-holomorphic on every component. If the class of
{lean}`u` is the class $`v_*[S^2]` of a sphere {lean}`v` of area {lean}`a`, such as a horizontal
sphere of the class $`[S^2 \times pt]`, then exactly one component of {lean}`u` is not constant. -/
theorem existsUnique_not_forall_eq_of_sphereIntegral_prod_torusSymplecticForm_eq
    (ha : 0 < a) (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {κ : Type} [Finite κ] {C : κ → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
    [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
    {k : ℕ∞ω} [NeZero k] (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
    {u : C((Σ i, C i), OnePoint ℂ × ∀ i, AddCircle (p i))}
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞
      fun z : C i ↦ u ⟨i, z⟩)
    (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
      fun z : C i ↦ u ⟨i, z⟩)
    {v : C(OnePoint ℂ, OnePoint ℂ × ∀ i, AddCircle (p i))}
    (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex v)
    (hv : sphereIntegral ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).val
      (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧) = a) :
    ∃! i, ¬ ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩ :=
  existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt e hu hhol hJ
    (isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p)
    (fun _ ↦ le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm hJ)
    h (by rw [hv]; linarith) (by rw [hv]; exact ha)

end TauCeti
