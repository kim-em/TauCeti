/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.WittenLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic regularity and compact resolvent of the Witten Laplacian on $`L^2` forms

Let $`M` be an oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a
smooth metric, of dimension $`m = k + l`, let $`f` be a smooth function on $`M` and $`t` a real
parameter, and let $`\Delta_t` be the self-adjoint Witten Laplacian on the space $`L^2\Omega^k(M)`
of square-integrable $`k`-forms ({name}`TauCeti.L2Form.wittenLaplacian`). This file proves that
$`\Delta_t` gains two Sobolev orders, locally and in the sense of distributions, that its eigenforms
are smooth, and that on a closed manifold it has compact resolvent. Compact resolvent and smoothness
of eigenforms are the inputs for a Hilbert basis of $`L^2\Omega^k(M)` consisting of smooth
eigenforms of $`\Delta_t`
({module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis`), the
setting of Witten's count of the low-lying eigenvalues of $`\Delta_t` as $`t \to \infty`.

An $`L^2` form $`u` acts on test forms through the metric, $`\beta \mapsto \langle u, \beta \rangle`
({name}`TauCeti.L2Form.testPairing`). For $`u` in the domain of $`\Delta_t`, the transpose of the
Witten Laplacian of test forms sends this functional to that of $`\Delta_t u`
({forward}`TauCeti.L2Form.localOperatorDualCLM_wittenLaplacianSection_testPairing`):

$`\langle u, \Delta_t \beta \rangle = \langle \Delta_t u, \beta \rangle` for every test form
$`\beta`,

since $`\Delta_t` is self-adjoint and extends the Witten Laplacian of compactly supported smooth
forms. The Witten Laplacian differs from the Hodge Laplacian by a zeroth-order operator, so it is of
Laplace type ({name}`TauCeti.isSectionLaplaceType_wittenLaplacianSection`), hence elliptic. The
elliptic regularity of operators on $`L^2` forms that are elliptic in this sense
({name}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_isSectionElliptic` and the lemmas around
it) therefore applies to $`\Delta_t`, in every degree and for every $`t`:

* $`u` is $`H^{s + 2}` wherever $`\Delta_t u` is $`H^s`
  ({forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_wittenLaplacian`), so the domain of
  $`\Delta_t` lies in $`H^2_{\mathrm{loc}}`
  ({forward}`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_wittenLaplacian`); the general lemmas
  also give the exact shift of $`H^s` singular supports and hypoellipticity, so $`u` is smooth
  exactly when $`\Delta_t u` is
  ({forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_iff_wittenLaplacian`, and
  {forward}`TauCeti.L2Form.mem_range_toL2Form_iff_wittenLaplacian` on a compact manifold);
* an eigenform, $`\Delta_t u = \mu u`, is $`H^s` near every point for every $`s`, by bootstrapping
  two orders at a time, so it agrees almost everywhere with a smooth form
  ({forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul`); on a compact
  manifold it is the class of a smooth form
  ({forward}`TauCeti.L2Form.mem_range_toL2Form_of_wittenLaplacian_eq_smul`), which is an eigenform
  of the Witten Laplacian of smooth forms
  ({forward}`TauCeti.L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul`).

On a compact manifold the domain of $`\Delta_t`, lying in $`H^2_{\mathrm{loc}}`, lies in $`H^2`, and
$`-1` is in the resolvent set of the nonnegative self-adjoint $`\Delta_t`, so $`\Delta_t` has
compact resolvent ({forward}`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`) by the criterion
{name}`TauCeti.L2Form.hasCompactResolvent_of_isLocallySobolevAt_two`, and its kernel, the space of
$`L^2` Witten-harmonic $`k`-forms, is finite-dimensional
({forward}`TauCeti.L2Form.finiteDimensional_ker_wittenLaplacian`).

## Main results

* {forward}`TauCeti.L2Form.localOperatorDualCLM_wittenLaplacianSection_testPairing`:
  $`\langle u, \Delta_t \beta \rangle = \langle \Delta_t u, \beta \rangle` for $`u` in the domain of
  $`\Delta_t` and every test form $`\beta`.
* {forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_wittenLaplacian`: the Witten Laplacian
  on $`L^2` forms gains two Sobolev orders.
* {forward}`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_wittenLaplacian`: the domain of
  $`\Delta_t` lies in $`H^2_{\mathrm{loc}}`.
* {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_iff_wittenLaplacian`,
  {forward}`TauCeti.L2Form.mem_range_toL2Form_iff_wittenLaplacian`: $`u` in the domain of
  $`\Delta_t` is smooth exactly when $`\Delta_t u` is.
* {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul`,
  {forward}`TauCeti.L2Form.mem_range_toL2Form_of_wittenLaplacian_eq_smul`,
  {forward}`TauCeti.L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul`: its eigenforms are
  smooth.
* {forward}`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`: on a closed manifold it has compact
  resolvent.
* {forward}`TauCeti.L2Form.finiteDimensional_ker_wittenLaplacian`: on a closed manifold its kernel
  is finite-dimensional.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692,
  Section 2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340 (the Witten Laplacian on a
  closed manifold, a self-adjoint operator with compact resolvent).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.5–6.8 (elliptic regularity and compactness).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenRegularity :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

/-! ### The Witten Laplacian as a distributional operator -/

/-- *The Witten Laplacian on $`L^2` forms is the distributional Witten Laplacian.* For {lean}`u` in
the domain of the Witten Laplacian on $`L^2` forms, the transpose of the Witten Laplacian of test
forms sends the functional $`\beta \mapsto \langle u, \beta \rangle` to the functional
$`\beta \mapsto \langle \Delta_t u, \beta \rangle`:
$`\langle u, \Delta_t \beta \rangle = \langle \Delta_t u, \beta \rangle` for every test form
$`\beta`. -/
theorem localOperatorDualCLM_wittenLaplacianSection_testPairing (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) :
    BundleTest.localOperatorDualCLM (wittenLaplacianSection o f t hkl)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (wittenLaplacianSection_mem_differentialOperators_two o f t hkl))
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) =
      testPairing (wittenLaplacian o f t hkl u) := by
  ext β
  set α := BundleTest.toCompactlySupportedForms M k β
  have hα := toL2Form_mem_domain_wittenLaplacian o f t hkl α
  rw [BundleTest.localOperatorDualCLM_apply, testPairing_eq_inner, testPairing_eq_inner,
    BundleTest.toCompactlySupportedForms_localOperatorCLM_wittenLaplacianSection,
    ← wittenLaplacian_toL2Form o f t hkl α hα]
  exact ((isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint u ⟨_, hα⟩).symm

/-- *Interior elliptic regularity for the Witten Laplacian on $`L^2` forms.* For {lean}`u` in the
domain of the Witten Laplacian on $`L^2` forms, if $`\Delta_t u` is $`H^s` near {lean}`x`, as a
functional on test forms, then {lean}`u` is $`H^{s + 2}` near {lean}`x`. -/
theorem isLocallySobolevAt_testPairing_of_wittenLaplacian (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) {s : ℝ} {x : M}
    (h : BundleTest.IsLocallySobolevAt s (testPairing (wittenLaplacian o f t hkl u)) x) :
    BundleTest.IsLocallySobolevAt (s + 2)
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x :=
  isLocallySobolevAt_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) u h

/-- *The domain of the Witten Laplacian on $`L^2` forms lies in $`H^2_{\mathrm{loc}}`.* Every
{lean}`u` in the domain of the Witten Laplacian on $`L^2` forms is $`H^2` near every point, as a
functional on test forms. -/
theorem isLocallySobolevAt_two_testPairing_wittenLaplacian (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x :=
  isLocallySobolevAt_two_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) u x

/-- *An element of the domain of the Witten Laplacian is smooth exactly when its Witten Laplacian
is.* For {lean}`u` in the domain of the Witten Laplacian on $`L^2` forms, {lean}`u` agrees almost
everywhere with a smooth form exactly when $`\Delta_t u` does. -/
theorem exists_smoothForm_ae_eq_iff_wittenLaplacian (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) :
    (∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) x =
            WithFiberMetric.toWithFiberMetric _ x (α.val x)) ↔
      ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          wittenLaplacian o f t hkl u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_iff_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) u

/-- *On a closed manifold, an element of the domain of the Witten Laplacian is a smooth form exactly
when its Witten Laplacian is.* On a compact manifold, for {lean}`u` in the domain of the Witten
Laplacian on $`L^2` forms, {lean}`u` is the class of a smooth form exactly when $`\Delta_t u` is. -/
theorem mem_range_toL2Form_iff_wittenLaplacian [CompactSpace M] (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) :
    (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) ∈
        LinearMap.range (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k) ↔
      wittenLaplacian o f t hkl u ∈
        LinearMap.range (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k) := by
  rw [← exists_smoothForm_ae_eq_iff_mem_range_toL2Form,
    ← exists_smoothForm_ae_eq_iff_mem_range_toL2Form, exists_smoothForm_ae_eq_iff_wittenLaplacian]

/-! ### Eigenforms -/

/-- *Eigenforms of the Witten Laplacian are smooth.* If {lean}`u` lies in the domain of the Witten
Laplacian on $`L^2` forms and $`\Delta_t u = \mu u`, then {lean}`u` agrees almost everywhere with a
smooth form. -/
theorem exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul (hkl : k + l = m)
    {u : (wittenLaplacian o f t hkl).domain} {μ : ℝ}
    (hu : wittenLaplacian o f t hkl u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) x =
          WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_of_apply_eq_smul_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) hu

/-- *On a closed manifold, eigenforms of the Witten Laplacian are smooth forms.* On a compact
manifold, if {lean}`u` lies in the domain of the Witten Laplacian on $`L^2` forms and
$`\Delta_t u = \mu u`, then {lean}`u` is the class of a smooth form. -/
theorem mem_range_toL2Form_of_wittenLaplacian_eq_smul [CompactSpace M] (hkl : k + l = m)
    {u : (wittenLaplacian o f t hkl).domain} {μ : ℝ}
    (hu : wittenLaplacian o f t hkl u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) :
    (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) ∈
      LinearMap.range (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k) :=
  (exists_smoothForm_ae_eq_iff_mem_range_toL2Form _).1
    (exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul o f t hkl hu)

/-- *On a closed manifold, eigenforms of the Witten Laplacian are smooth eigenforms.* On a compact
manifold, if {lean}`u` lies in the domain of the Witten Laplacian on $`L^2` forms and
$`\Delta_t u = \mu u`, then {lean}`u` is the class of a smooth form $`\alpha` with
$`\Delta_t \alpha = \mu \alpha`. This is the Witten analogue of
{name}`TauCeti.L2Form.exists_toL2Form_eq_of_hodgeLaplacian_eq_smul`, with the same proof. -/
theorem exists_toL2Form_eq_of_wittenLaplacian_eq_smul [CompactSpace M] (hkl : k + l = m)
    {u : (wittenLaplacian o f t hkl).domain} {μ : ℝ}
    (hu : wittenLaplacian o f t hkl u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α) = u ∧
        TauCeti.wittenLaplacian o f t hkl α = μ • α := by
  obtain ⟨β, hβ⟩ := mem_range_toL2Form_of_wittenLaplacian_eq_smul o f t hkl hu
  refine ⟨β, by simpa using hβ, ?_⟩
  -- `[Δ_t β] = Δ_t [β] = Δ_t u = μ • u = [μ • β]`, and taking classes is injective.
  have hβu : (⟨_, hβ ▸ u.property⟩ : (wittenLaplacian o f t hkl).domain) = u := Subtype.ext hβ
  have h : compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
      (compactlySupportedForms.wittenLaplacian o f t hkl β) =
        compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k (μ • β) := by
    rw [← wittenLaplacian_toL2Form o f t hkl β (hβ ▸ u.property), map_smul, hβu, hu, hβ]
  simpa using congrArg Subtype.val (compactlySupportedForms.toL2Form_injective h)

/-! ### Compact resolvent -/

/-- *The Witten Laplacian on $`L^2` forms has compact resolvent.* On a compact oriented Riemannian
manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, the self-adjoint
Witten Laplacian $`\Delta_t = d_t^* d_t + d_t d_t^*` on the space $`L^2\Omega^k(M)` of
square-integrable {lean}`k`-forms has compact resolvent, in every degree {lean}`k` and for every
smooth function {lean}`f` and every real {lean}`t`. -/
theorem hasCompactResolvent_wittenLaplacian [CompactSpace M] (hkl : k + l = m) :
    (wittenLaplacian o f t hkl).HasCompactResolvent :=
  hasCompactResolvent_of_isLocallySobolevAt_two
    (neg_one_mem_continuousResolventSet_wittenLaplacian o f t hkl)
    (isLocallySobolevAt_two_testPairing_wittenLaplacian o f t hkl)

/-- *The $`L^2` Witten-harmonic forms of a closed manifold form a finite-dimensional space.* On a
compact oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth
metric, the kernel of the Witten Laplacian on $`L^2\Omega^k(M)` is finite-dimensional. -/
theorem finiteDimensional_ker_wittenLaplacian [CompactSpace M] (hkl : k + l = m) :
    FiniteDimensional ℝ (wittenLaplacian o f t hkl).ker :=
  (hasCompactResolvent_wittenLaplacian o f t hkl).finiteDimensional_ker

end L2Form

end TauCeti
