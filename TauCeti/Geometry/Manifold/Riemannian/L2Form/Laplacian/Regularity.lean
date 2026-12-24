/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic regularity on $`L^2` forms, and for the Hodge Laplacian

Let $`M` be an oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a
smooth metric, of dimension $`m = k + 2 + l`, and let $`\Delta` be the self-adjoint Hodge Laplacian
on the space $`L^2\Omega^{k+1}(M)` of square-integrable $`(k + 1)`-forms
({name}`TauCeti.L2Form.hodgeLaplacian`). This file proves that $`\Delta` gains two Sobolev orders,
locally and in the sense of distributions, and that it is hypoelliptic: an element of its domain is
smooth wherever its Laplacian is.

An $`L^2` form $`u` acts on test forms through the metric, $`\beta \mapsto \langle u, \beta \rangle`
({name}`TauCeti.L2Form.testPairing`). For $`u` in the domain of $`\Delta`, the transpose of the
Hodge Laplacian of test forms sends this functional to that of $`\Delta u`
({forward}`TauCeti.L2Form.localOperatorDualCLM_hodgeLaplacianSection_testPairing`):

$`\langle u, \Delta \beta \rangle = \langle \Delta u, \beta \rangle` for every test form $`\beta`,

since $`\Delta` is self-adjoint and extends the Hodge Laplacian of compactly supported smooth forms.
The Hodge Laplacian is of Laplace type, hence elliptic, and elliptic operators shift the $`H^s`
singular support exactly by their order
({name}`TauCeti.IsSectionElliptic.sobolevSingularSupport_localOperatorDualCLM`). The consequences of
this for any operator $`T` on $`L^2` forms whose graph is tested in this way by an elliptic
differential operator of order at most two are proved first, for $`T u` in place of $`\Delta u`
({forward}`TauCeti.L2Form.sobolevSingularSupport_testPairing_apply_of_isSectionElliptic` and the
lemmas after it); they also give the smoothness of the eigenforms of $`T`
({forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_apply_eq_smul_of_isSectionElliptic`), and they
apply to the Witten Laplacian in
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Regularity`. Hence:

* $`u` is $`H^{s + 2}` near a point exactly when $`\Delta u` is $`H^s` there
  ({forward}`TauCeti.L2Form.sobolevSingularSupport_testPairing_hodgeLaplacian`); in particular $`u`
  is $`H^{s + 2}` wherever $`\Delta u` is $`H^s`
  ({forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian`);
* since $`L^2` forms are $`H^0` near every point
  ({name}`TauCeti.L2Form.isLocallySobolevAt_zero_testPairing`), the domain of $`\Delta` lies in
  $`H^2_{\mathrm{loc}}`: its elements are $`H^2` near every point
  ({forward}`TauCeti.L2Form.isLocallySobolevAt_two_testPairing`);
* $`u` and $`\Delta u` have the same singular support
  ({forward}`TauCeti.L2Form.singularSupport_testPairing_hodgeLaplacian`);
* $`u` agrees almost everywhere with a smooth form exactly when $`\Delta u` does
  ({forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_iff_hodgeLaplacian`); on a compact manifold,
  $`u` is the class of a smooth form exactly when $`\Delta u` is
  ({forward}`TauCeti.L2Form.mem_range_toL2Form_iff_hodgeLaplacian`).

The kernel of $`\Delta` is the $`L^2` harmonic space $`\mathcal{H}^{k+1}` of weakly closed and
weakly coclosed forms ({name}`TauCeti.L2Form.ker_hodgeLaplacian`), so this gives *Weyl's lemma*: an
$`L^2` harmonic form is $`H^s` near every point, for every real $`s`
({forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_mem_harmonicSpace`), and agrees almost
everywhere with a smooth form
({forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_mem_harmonicSpace`). On a compact manifold,
$`\mathcal{H}^{k+1}` therefore consists of the classes of the smooth harmonic forms
({forward}`TauCeti.L2Form.mem_harmonicSpace_iff_exists_mem_harmonicForms`).

An $`L^2` form $`u` whose weak codifferential and weak exterior derivative are the classes of
compactly supported smooth forms $`a` and $`b` lies in the domain of $`\Delta`, with
$`\Delta u = d a + d^* b`
({forward}`TauCeti.L2Form.mem_graph_hodgeLaplacian_of_mem_graph_weakCodifferential`), so it agrees
almost everywhere with a smooth form
({forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_mem_graph_weakCodifferential`). This is the
regularity step of the Hodge theorem on a closed manifold: a weak solution $`u` of $`du = f`,
$`d\cdot u = 0`, with $`f` smooth, is smooth.

## Main results

* {forward}`TauCeti.L2Form.sobolevSingularSupport_testPairing_apply_of_isSectionElliptic`,
  {forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_isSectionElliptic`,
  {forward}`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_of_isSectionElliptic`,
  {forward}`TauCeti.L2Form.singularSupport_testPairing_apply_of_isSectionElliptic`,
  {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_iff_of_isSectionElliptic`: an operator on $`L^2`
  forms that is elliptic of order two in the sense of distributions gains two Sobolev orders, has
  domain in $`H^2_{\mathrm{loc}}` and is hypoelliptic.
* {forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_apply_eq_smul_of_isSectionElliptic`,
  {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_apply_eq_smul_of_isSectionElliptic`: its
  eigenforms are smooth.
* {forward}`TauCeti.L2Form.localOperatorDualCLM_hodgeLaplacianSection_testPairing`:
  $`\langle u, \Delta \beta \rangle = \langle \Delta u, \beta \rangle` for $`u` in the domain of
  $`\Delta` and every test form $`\beta`.
* {forward}`TauCeti.L2Form.sobolevSingularSupport_testPairing_hodgeLaplacian`,
  {forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian`: the Hodge Laplacian on
  $`L^2` forms gains two Sobolev orders.
* {forward}`TauCeti.L2Form.isLocallySobolevAt_two_testPairing`: the domain of $`\Delta` lies in
  $`H^2_{\mathrm{loc}}`.
* {forward}`TauCeti.L2Form.singularSupport_testPairing_hodgeLaplacian`,
  {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_iff_hodgeLaplacian`,
  {forward}`TauCeti.L2Form.mem_range_toL2Form_iff_hodgeLaplacian`: it is hypoelliptic.
* {forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul`,
  {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul`: eigenforms of the
  Hodge Laplacian on $`L^2` forms are smooth.
* {forward}`TauCeti.L2Form.exists_toL2Form_eq_of_hodgeLaplacian_eq_smul`: on a compact manifold,
  they are the classes of smooth eigenforms of the Hodge Laplacian of smooth forms.
* {forward}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_mem_harmonicSpace`: *Weyl's lemma*, an
  $`L^2` harmonic form is $`H^s` near every point, for every real $`s`.
* {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_mem_harmonicSpace`,
  {forward}`TauCeti.L2Form.mem_harmonicSpace_iff_exists_mem_harmonicForms`: $`L^2` harmonic forms
  are smooth; on a compact manifold they are the classes of the smooth harmonic forms.
* {forward}`TauCeti.L2Form.mem_graph_hodgeLaplacian_of_mem_graph_weakCodifferential`,
  {forward}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_mem_graph_weakCodifferential`: an $`L^2` form
  whose weak exterior derivative and weak codifferential are smooth is smooth.

## References

* H. Weyl, _The method of orthogonal projection in potential theory_, Duke Math. J. 7 (1940),
  411–444 (harmonic forms in $`L^2` are smooth).
* K. Kodaira, _Harmonic fields in Riemannian manifolds (generalized potential theory)_, Ann. of
  Math. 50 (1949), 587–665.
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.5–6.8 (elliptic regularity and the Hodge theorem).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 and Appendix B.1 (local Sobolev spaces on manifolds and elliptic regularity).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacianRegularity :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-! ### Operators that are elliptic in the sense of distributions -/

section Elliptic

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯}
  {hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ 2}
  {T : L2Form 𝓘(ℝ, CoordinateSpace n) M k →ₗ.[ℝ] L2Form 𝓘(ℝ, CoordinateSpace n) M k}

/-- *An operator on $`L^2` forms which is elliptic of order two in the sense of distributions gains
two Sobolev orders.* Let {lean}`T` be an operator on $`L^2` forms whose graph is tested by an
elliptic differential operator {lean}`P` of order at most two on the form bundle:
$`\langle u, P \beta \rangle = \langle T u, \beta \rangle` for {lean}`u` in the domain of {lean}`T`
and every test form $`\beta`. Then for every real {lean}`s` the $`H^s` singular support of
{lean}`T u` is the $`H^{s + 2}` singular support of {lean}`u`, as functionals on test forms. -/
theorem sobolevSingularSupport_testPairing_apply_of_isSectionElliptic
    (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hT : ∀ u : T.domain, BundleTest.localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) = testPairing (T u))
    (u : T.domain) (s : ℝ) :
    BundleTest.sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s (testPairing (T u)) =
      BundleTest.sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s + 2)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) := by
  rw [← hT u, hσ.sobolevSingularSupport_localOperatorDualCLM]
  norm_num

/-- *Interior elliptic regularity in the sense of distributions.* If the graph of an operator
{lean}`T` on $`L^2` forms is tested by an elliptic differential operator of order at most two,
{lean}`u` lies in the domain of {lean}`T` and {lean}`T u` is $`H^s` near {lean}`x`, as a functional
on test forms, then {lean}`u` is $`H^{s + 2}` near {lean}`x`. -/
theorem isLocallySobolevAt_testPairing_of_isSectionElliptic (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hT : ∀ u : T.domain, BundleTest.localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) = testPairing (T u))
    (u : T.domain) {s : ℝ} {x : M}
    (h : BundleTest.IsLocallySobolevAt s (testPairing (T u)) x) :
    BundleTest.IsLocallySobolevAt (s + 2)
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x := by
  have h' : x ∉ BundleTest.sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s
      (testPairing (T u)) := fun hx ↦ (BundleTest.mem_sobolevSingularSupport_iff.1 hx) h
  rw [sobolevSingularSupport_testPairing_apply_of_isSectionElliptic hσ hT u s,
    BundleTest.mem_sobolevSingularSupport_iff, not_not] at h'
  exact h'

/-- *The domain lies in $`H^2_{\mathrm{loc}}`.* If the graph of an operator {lean}`T` on $`L^2`
forms is tested by an elliptic differential operator of order at most two, every {lean}`u` in the
domain of {lean}`T` is $`H^2` near every point, as a functional on test forms, since {lean}`u` and
{lean}`T u` are square integrable, hence $`H^0` near every point. -/
theorem isLocallySobolevAt_two_testPairing_of_isSectionElliptic (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hT : ∀ u : T.domain, BundleTest.localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) = testPairing (T u))
    (u : T.domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x := by
  simpa using isLocallySobolevAt_testPairing_of_isSectionElliptic hσ hT u
    (isLocallySobolevAt_zero_testPairing _ x)

/-- *Hypoellipticity in the sense of distributions.* If the graph of an operator {lean}`T` on $`L^2`
forms is tested by an elliptic differential operator of order at most two, then for {lean}`u` in the
domain of {lean}`T`, {lean}`u` and {lean}`T u` have the same singular support, as functionals on
test forms. -/
theorem singularSupport_testPairing_apply_of_isSectionElliptic (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hT : ∀ u : T.domain, BundleTest.localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) = testPairing (T u))
    (u : T.domain) :
    BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n) (testPairing (T u)) =
      BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) := by
  simp_rw [BundleTest.singularSupport_eq_closure_iUnion_sobolevSingularSupport,
    sobolevSingularSupport_testPairing_apply_of_isSectionElliptic hσ hT u]
  congr 1
  exact (Equiv.addRight (2 : ℝ)).iSup_comp (g := fun s ↦ BundleTest.sobolevSingularSupport
    𝓘(ℝ, CoordinateSpace n) s (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)))

/-- *Smoothness of {lean}`u` and of {lean}`T u` agree.* If the graph of an operator {lean}`T` on
$`L^2` forms is tested by an elliptic differential operator of order at most two, then for {lean}`u`
in the domain of {lean}`T`, {lean}`u` agrees almost everywhere with a smooth form exactly when
{lean}`T u` does. -/
theorem exists_smoothForm_ae_eq_iff_of_isSectionElliptic (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hT : ∀ u : T.domain, BundleTest.localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) = testPairing (T u))
    (u : T.domain) :
    (∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) x =
            WithFiberMetric.toWithFiberMetric _ x (α.val x)) ↔
      ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          T u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) := by
  rw [← singularSupport_testPairing_eq_empty_iff, ← singularSupport_testPairing_eq_empty_iff,
    singularSupport_testPairing_apply_of_isSectionElliptic hσ hT]

/-- *Eigenforms are $`H^s` for every {lean}`s`.* If the graph of an operator {lean}`T` on $`L^2`
forms is tested by an elliptic differential operator of order at most two, {lean}`u` lies in the
domain of {lean}`T` and $`T u = \mu u`, then {lean}`u` is $`H^s` near every point, for every real
{lean}`s`, as a functional on test forms. -/
theorem isLocallySobolevAt_testPairing_of_apply_eq_smul_of_isSectionElliptic
    (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hT : ∀ u : T.domain, BundleTest.localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) = testPairing (T u))
    {u : T.domain} {μ : ℝ} (hu : T u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) (s : ℝ)
    (x : M) :
    BundleTest.IsLocallySobolevAt s (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x := by
  -- Since `T u = μ u`, each gain of two Sobolev orders for `T u` is one for `u`.
  have h (j : ℕ) (y : M) : BundleTest.IsLocallySobolevAt (2 * j)
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) y := by
    induction j generalizing y with
    | zero => simpa using isLocallySobolevAt_zero_testPairing _ y
    | succ j ih =>
      have h₂ := isLocallySobolevAt_testPairing_of_isSectionElliptic hσ hT u (s := 2 * j) (x := y)
        (by rw [hu, testPairing_smul]; exact (ih y).smul μ)
      exact h₂.mono (by push_cast; linarith)
  obtain ⟨j, hj⟩ := exists_nat_ge (s / 2)
  exact (h j x).mono (by linarith)

/-- *Eigenforms are smooth.* If the graph of an operator {lean}`T` on $`L^2` forms is tested by an
elliptic differential operator of order at most two, {lean}`u` lies in the domain of {lean}`T` and
$`T u = \mu u`, then {lean}`u` agrees almost everywhere with a smooth form. -/
theorem exists_smoothForm_ae_eq_of_apply_eq_smul_of_isSectionElliptic
    (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hT : ∀ u : T.domain, BundleTest.localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) = testPairing (T u))
    {u : T.domain} {μ : ℝ} (hu : T u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) x =
          WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty _ <|
    Set.eq_empty_of_forall_notMem fun _ ↦
      BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.2 <|
        Filter.Eventually.of_forall fun y s ↦
          isLocallySobolevAt_testPairing_of_apply_eq_smul_of_isSectionElliptic hσ hT hu s y

end Elliptic

/-! ### The Hodge Laplacian as a distributional operator -/

/-- *The Hodge Laplacian on $`L^2` forms is the distributional Hodge Laplacian.* For {lean}`u` in
the domain of the Hodge Laplacian on $`L^2` forms, the transpose of the Hodge Laplacian of test
forms sends the functional $`\beta \mapsto \langle u, \beta \rangle` to the functional
$`\beta \mapsto \langle \Delta u, \beta \rangle`:
$`\langle u, \Delta \beta \rangle = \langle \Delta u, \beta \rangle` for every test form $`\beta`.
-/
theorem localOperatorDualCLM_hodgeLaplacianSection_testPairing (hkl : k + 1 + 1 + l = m)
    (hkl' : k + 1 + (l + 1) = m) (u : (hodgeLaplacian o hkl).domain) :
    BundleTest.localOperatorDualCLM (hodgeLaplacianSection o hkl')
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (hodgeLaplacianSection_mem_differentialOperators_two o hkl'))
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) =
      testPairing (hodgeLaplacian o hkl u) := by
  ext β
  set α := BundleTest.toCompactlySupportedForms M (k + 1) β
  have hα := toL2Form_mem_domain_hodgeLaplacian o hkl α
  rw [BundleTest.localOperatorDualCLM_apply, testPairing_eq_inner, testPairing_eq_inner,
    BundleTest.toCompactlySupportedForms_localOperatorCLM_hodgeLaplacianSection,
    ← hodgeLaplacian_toL2Form o hkl α hα]
  exact ((isSelfAdjoint_hodgeLaplacian o hkl).isFormalAdjoint u ⟨_, hα⟩).symm

/-- *The Hodge Laplacian on $`L^2` forms gains two Sobolev orders.* For {lean}`u` in the domain of
the Hodge Laplacian on $`L^2` forms and every real {lean}`s`, the $`H^s` singular support of
$`\Delta u` is the $`H^{s + 2}` singular support of {lean}`u`, as functionals on test forms. -/
theorem sobolevSingularSupport_testPairing_hodgeLaplacian (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) (s : ℝ) :
    BundleTest.sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s
        (testPairing (hodgeLaplacian o hkl u)) =
      BundleTest.sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s + 2)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :=
  have hkl' : k + 1 + (l + 1) = m := by omega
  sobolevSingularSupport_testPairing_apply_of_isSectionElliptic
    (isSectionLaplaceType_hodgeLaplacianSection o hkl').isSectionElliptic
    (localOperatorDualCLM_hodgeLaplacianSection_testPairing o hkl hkl') u s

/-- *Interior elliptic regularity for the Hodge Laplacian on $`L^2` forms.* For {lean}`u` in the
domain of the Hodge Laplacian on $`L^2` forms, if $`\Delta u` is $`H^s` near {lean}`x`, as a
functional on test forms, then {lean}`u` is $`H^{s + 2}` near {lean}`x`. -/
theorem isLocallySobolevAt_testPairing_of_hodgeLaplacian (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) {s : ℝ} {x : M}
    (h : BundleTest.IsLocallySobolevAt s (testPairing (hodgeLaplacian o hkl u)) x) :
    BundleTest.IsLocallySobolevAt (s + 2)
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) x :=
  have hkl' : k + 1 + (l + 1) = m := by omega
  isLocallySobolevAt_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_hodgeLaplacianSection o hkl').isSectionElliptic
    (localOperatorDualCLM_hodgeLaplacianSection_testPairing o hkl hkl') u h

/-- *The domain of the Hodge Laplacian on $`L^2` forms lies in $`H^2_{\mathrm{loc}}`.* Every
{lean}`u` in the domain of the Hodge Laplacian on $`L^2` forms is $`H^2` near every point, as a
functional on test forms, since {lean}`u` and $`\Delta u` are square integrable, hence $`H^0` near
every point. -/
theorem isLocallySobolevAt_two_testPairing (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) x :=
  have hkl' : k + 1 + (l + 1) = m := by omega
  isLocallySobolevAt_two_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_hodgeLaplacianSection o hkl').isSectionElliptic
    (localOperatorDualCLM_hodgeLaplacianSection_testPairing o hkl hkl') u x

/-- *The Hodge Laplacian on $`L^2` forms is hypoelliptic.* For {lean}`u` in the domain of the Hodge
Laplacian on $`L^2` forms, {lean}`u` and $`\Delta u` have the same singular support, as functionals
on test forms. -/
theorem singularSupport_testPairing_hodgeLaplacian (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) :
    BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n) (testPairing (hodgeLaplacian o hkl u)) =
      BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n)
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :=
  have hkl' : k + 1 + (l + 1) = m := by omega
  singularSupport_testPairing_apply_of_isSectionElliptic
    (isSectionLaplaceType_hodgeLaplacianSection o hkl').isSectionElliptic
    (localOperatorDualCLM_hodgeLaplacianSection_testPairing o hkl hkl') u

/-- *An element of the domain of the Hodge Laplacian is smooth exactly when its Laplacian is.* For
{lean}`u` in the domain of the Hodge Laplacian on $`L^2` forms, {lean}`u` agrees almost everywhere
with a smooth form exactly when $`\Delta u` does. -/
theorem exists_smoothForm_ae_eq_iff_hodgeLaplacian (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) :
    (∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) x =
            WithFiberMetric.toWithFiberMetric _ x (α.val x)) ↔
      ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          hodgeLaplacian o hkl u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  have hkl' : k + 1 + (l + 1) = m := by omega
  exists_smoothForm_ae_eq_iff_of_isSectionElliptic
    (isSectionLaplaceType_hodgeLaplacianSection o hkl').isSectionElliptic
    (localOperatorDualCLM_hodgeLaplacianSection_testPairing o hkl hkl') u

/-- *On a closed manifold, an element of the domain of the Hodge Laplacian is a smooth form
exactly when its Laplacian is.* On a compact manifold, for {lean}`u` in the domain of the Hodge
Laplacian on $`L^2` forms, {lean}`u` is the class of a smooth form exactly when $`\Delta u` is. -/
theorem mem_range_toL2Form_iff_hodgeLaplacian [CompactSpace M] (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) :
    (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ∈
        LinearMap.range (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ↔
      hodgeLaplacian o hkl u ∈ LinearMap.range (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) := by
  rw [← exists_smoothForm_ae_eq_iff_mem_range_toL2Form,
    ← exists_smoothForm_ae_eq_iff_mem_range_toL2Form, exists_smoothForm_ae_eq_iff_hodgeLaplacian]

/-! ### Regularity of eigenforms -/

/-- *Eigenforms of the Hodge Laplacian on $`L^2` forms are $`H^s` for every {lean}`s`.* For
{lean}`u` in the domain of the Hodge Laplacian on $`L^2` forms with $`\Delta u = c \cdot u`, the
functional $`\beta \mapsto \langle u, \beta \rangle` on test forms is $`H^s` near every point, for
every real {lean}`s`. -/
theorem isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) {c : ℝ}
    (hu : hodgeLaplacian o hkl u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) (s : ℝ)
    (x : M) :
    BundleTest.IsLocallySobolevAt s
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) x := by
  -- If `u` is `H^(2N)` everywhere, then so is `Δ u = c • u`, so `u` is `H^(2N + 2)` everywhere.
  have h (N : ℕ) (y : M) : BundleTest.IsLocallySobolevAt (2 * N)
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) y := by
    induction N generalizing y with
    | zero => simpa using isLocallySobolevAt_zero_testPairing _ y
    | succ N ih =>
      have h := isLocallySobolevAt_testPairing_of_hodgeLaplacian o hkl u (s := 2 * N) (x := y)
        (by rw [hu, testPairing_smul]; exact (ih y).smul c)
      convert h using 1
      push_cast
      ring
  exact (h ⌈s / 2⌉₊ x).mono (by linarith [Nat.le_ceil (s / 2)])

/-- *Eigenforms of the Hodge Laplacian on $`L^2` forms are smooth.* On an oriented Riemannian
manifold without boundary, if {lean}`u` lies in the domain of the Hodge Laplacian on $`L^2` forms
and $`\Delta u = c \cdot u`, then {lean}`u` agrees almost everywhere with a smooth form. -/
theorem exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) {c : ℝ}
    (hu : hodgeLaplacian o hkl u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) x =
          WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty _ <|
    Set.eq_empty_of_forall_notMem fun _ ↦
      BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.2 <|
        Filter.Eventually.of_forall fun y s ↦
          isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul o hkl u hu s y

/-- *On a closed manifold, eigenforms of the Hodge Laplacian on $`L^2` forms are smooth eigenforms.*
On a compact oriented Riemannian manifold without boundary, if {lean}`u` lies in the domain of the
Hodge Laplacian on $`L^2` forms and $`\Delta u = c \cdot u`, then {lean}`u` is the class of a smooth
form $`\alpha` with $`\Delta\alpha = c \cdot \alpha`. -/
theorem exists_toL2Form_eq_of_hodgeLaplacian_eq_smul [CompactSpace M] (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) {c : ℝ}
    (hu : hodgeLaplacian o hkl u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = u ∧
        SmoothForm.hodgeLaplacian o (by omega : k + 1 + (l + 1) = m) α = c • α := by
  obtain ⟨β, hβ⟩ := (exists_smoothForm_ae_eq_iff_mem_range_toL2Form _).1
    (exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul o hkl u hu)
  refine ⟨β, by simpa using hβ, ?_⟩
  -- `[Δβ] = Δ [β] = Δ u = c • u = [c • β]`, and taking classes is injective.
  have hβu : (⟨_, hβ ▸ u.property⟩ : (hodgeLaplacian o hkl).domain) = u :=
    Subtype.ext hβ
  have h : toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      (compactlySupportedForms.hodgeLaplacian o (by omega : k + 1 + (l + 1) = m) β) =
        toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) (c • β) := by
    rw [← hodgeLaplacian_toL2Form o hkl β (hβ ▸ u.property), map_smul, hβu, hu, hβ]
  simpa using congrArg Subtype.val (toL2Form_injective h)

/-! ### $`L^2` harmonic forms -/

/-- An $`L^2` form in the harmonic space is annihilated, as a functional on test forms, by the
transpose of the Hodge Laplacian: $`\langle u, \Delta \beta \rangle = 0` for every test form
$`\beta`. -/
theorem localOperatorDualCLM_hodgeLaplacianSection_testPairing_eq_zero (hkl : k + 1 + 1 + l = m)
    (hkl' : k + 1 + (l + 1) = m) {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)}
    (hu : u ∈ harmonicSpace o hkl) :
    BundleTest.localOperatorDualCLM (hodgeLaplacianSection o hkl')
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (hodgeLaplacianSection_mem_differentialOperators_two o hkl')) (testPairing u) = 0 := by
  obtain ⟨v, rfl, hv⟩ := LinearPMap.mem_ker_iff.1 ((ker_hodgeLaplacian o hkl).symm ▸ hu)
  rw [localOperatorDualCLM_hodgeLaplacianSection_testPairing o hkl hkl' v, hv, testPairing_zero]

/-- *Weyl's lemma for $`L^2` harmonic forms.* On an oriented Riemannian manifold without boundary,
an $`L^2` form {lean}`u` that is weakly closed and weakly coclosed is $`H^s` near every point, for
every real {lean}`s`, as a distribution: the functional $`\beta \mapsto \langle u, \beta \rangle` on
test forms has empty $`H^s` singular support.
-/
theorem isLocallySobolevAt_testPairing_of_mem_harmonicSpace (hkl : k + 1 + 1 + l = m)
    {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)} (hu : u ∈ harmonicSpace o hkl) (s : ℝ)
    (x : M) : BundleTest.IsLocallySobolevAt s (testPairing u) x := by
  obtain ⟨v, rfl, hv⟩ := LinearPMap.mem_ker_iff.1 ((ker_hodgeLaplacian o hkl).symm ▸ hu)
  have h := isLocallySobolevAt_testPairing_of_hodgeLaplacian o hkl v (s := s - 2)
    (by rw [hv, testPairing_zero]; exact BundleTest.isLocallySobolevAt_zero _ x)
  simpa using h

/-- *$`L^2` harmonic forms are smooth.* On an oriented Riemannian manifold without boundary, an
$`L^2` form that is weakly closed and weakly coclosed agrees almost everywhere with a smooth form.
-/
theorem exists_smoothForm_ae_eq_of_mem_harmonicSpace (hkl : k + 1 + 1 + l = m)
    {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)} (hu : u ∈ harmonicSpace o hkl) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty u <|
    Set.eq_empty_of_forall_notMem fun _ ↦
      BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.2 <|
        Filter.Eventually.of_forall fun y s ↦
          isLocallySobolevAt_testPairing_of_mem_harmonicSpace o hkl hu s y

/-- *The $`L^2` harmonic forms of a closed manifold are the harmonic forms.* On a compact oriented
Riemannian manifold without boundary, an $`L^2` form is weakly closed and weakly coclosed exactly
when it is the class of a smooth harmonic form. -/
theorem mem_harmonicSpace_iff_exists_mem_harmonicForms [CompactSpace M] (hkl : k + 1 + 1 + l = m)
    {l' : ℕ} (hkl' : k + 1 + l' = m) {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)} :
    u ∈ harmonicSpace o hkl ↔
      ∃ α : compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1),
        (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) ∈ harmonicForms o hkl' ∧
          toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) α = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨α, hα, hαu⟩ ↦
    hαu ▸ (toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl' α).2 hα⟩
  obtain ⟨α, rfl⟩ := (exists_smoothForm_ae_eq_iff_mem_range_toL2Form u).1
    (exists_smoothForm_ae_eq_of_mem_harmonicSpace o hkl hu)
  exact ⟨α, (toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl' α).1 hu, rfl⟩

/-! ### Weak solutions of $`d u = b`, $`d^* u = a` -/

/-- If the weak codifferential and the weak exterior derivative of an $`L^2` form {lean}`u` are the
classes of compactly supported smooth forms {lean}`a` and {lean}`b`, then {lean}`u` lies in the
domain of the Hodge Laplacian on $`L^2` forms, with $`\Delta u` the class of $`d a + d^* b`. -/
theorem mem_graph_hodgeLaplacian_of_mem_graph_weakCodifferential (hkl : k + 1 + 1 + l = m)
    {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)}
    {a : compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M k}
    {b : compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1 + 1)}
    (ha : (u, toL2Form 𝓘(ℝ, CoordinateSpace n) M k a) ∈
      (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).graph)
    (hb : (u, toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1 + 1) b) ∈ (weakExtDeriv o hkl).graph) :
    (u, toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k a +
          compactlySupportedForms.codifferential o hkl b)) ∈
      (hodgeLaplacian o hkl).graph := by
  rw [hodgeLaplacian_def, LinearPMap.mem_graph_add_iff, map_add]
  refine ⟨_, _, LinearPMap.mem_graph_adjointComp_iff.2 ⟨_, ha, ?_⟩,
    LinearPMap.mem_graph_adjointComp_iff.2 ⟨_, hb, ?_⟩, rfl⟩
  · -- The adjoint of the weak codifferential extends `d` on compactly supported smooth forms.
    exact LinearPMap.le_graph_iff.2
      (toL2Operator_mextDerivₗ_le_adjoint_weakCodifferential o (l := l + 1) (by omega))
      ((mem_graph_toL2Operator_iff _).2 ⟨_, rfl, rfl⟩)
  · -- The adjoint of the weak exterior derivative extends `d*` on compactly supported smooth
    -- forms.
    exact LinearPMap.le_graph_iff.2 (toL2Operator_codifferential_le_adjoint_weakExtDeriv o hkl)
      ((mem_graph_toL2Operator_iff _).2 ⟨_, rfl, rfl⟩)

/-- *An $`L^2` form whose weak differential and codifferential are smooth is smooth.* On an oriented
Riemannian manifold without boundary, if the weak codifferential and the weak exterior derivative of
an $`L^2` form {lean}`u` are the classes of compactly supported smooth forms, then {lean}`u` agrees
almost everywhere with a smooth form. -/
theorem exists_smoothForm_ae_eq_of_mem_graph_weakCodifferential (hkl : k + 1 + 1 + l = m)
    {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)}
    {a : compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M k}
    {b : compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1 + 1)}
    (ha : (u, toL2Form 𝓘(ℝ, CoordinateSpace n) M k a) ∈
      (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).graph)
    (hb : (u, toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1 + 1) b) ∈ (weakExtDeriv o hkl).graph) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) := by
  have h := mem_graph_hodgeLaplacian_of_mem_graph_weakCodifferential o hkl ha hb
  have hu := LinearPMap.mem_domain_of_mem_graph h
  refine (exists_smoothForm_ae_eq_iff_hodgeLaplacian o hkl ⟨u, hu⟩).2
    ⟨(compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k a +
      compactlySupportedForms.codifferential o hkl b).val, ?_⟩
  rw [← (LinearPMap.image_iff hu).2 h]
  exact coeFn_toL2Form _

end L2Form

end TauCeti
