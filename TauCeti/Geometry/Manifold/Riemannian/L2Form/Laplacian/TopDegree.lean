/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge Laplacian on $`L^2` top forms: compact resolvent and eigenforms

Let $`M` be an oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a
smooth metric, of dimension $`m = k + 1`. On smooth top forms every form is closed and the Hodge
Laplacian is $`\Delta = d d^*`, and its realization on the space $`L^2\Omega^m(M)` of
square-integrable top forms is $`(d^*_w)^\dagger d^*_w`, for the weak codifferential $`d^*_w` of top
forms ({name}`TauCeti.L2Form.weakCodifferential`). It is self-adjoint
({name}`TauCeti.L2Form.isSelfAdjoint_adjointComp_weakCodifferential`), and its kernel consists of
the weakly coclosed top forms ({name}`TauCeti.L2Form.ker_adjointComp_weakCodifferential`). This file
proves the elliptic and spectral properties that
{module}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent` and
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Eigenbasis` give in the
intermediate degrees, and
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Function` gives on
functions. They are the case $`t = 0` of the results for the Witten Laplacian on $`L^2` forms
({name}`TauCeti.L2Form.wittenLaplacian`), which is $`(d^*_w)^\dagger d^*_w` on top forms at $`t = 0`
({name}`TauCeti.L2Form.wittenLaplacian_zero_eq_adjointComp_weakCodifferential`).

* *Distributional Laplacian.* For $`u` in the domain of $`(d^*_w)^\dagger d^*_w`, the transpose of
  the Hodge Laplacian of test top forms sends the functional
  $`\beta \mapsto \langle u, \beta \rangle` to that of $`(d^*_w)^\dagger d^*_w u`
  ({forward (full := TauCeti.L2Form.localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential)}`localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential`,
  in the namespace {name}`TauCeti.L2Form`), since $`(d^*_w)^\dagger d^*_w` is self-adjoint and
  extends $`\Delta` on compactly supported smooth top forms. As $`\Delta` is of Laplace type, the
  domain lies in $`H^2_{\mathrm{loc}}`
  ({forward}`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_adjointComp_weakCodifferential`).
* *Compact resolvent.* On a compact manifold, $`(d^*_w)^\dagger d^*_w` has compact resolvent
  ({forward}`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakCodifferential`), as the Witten
  Laplacian does ({name}`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`). In particular the
  weakly coclosed $`L^2` top forms form a finite-dimensional space
  ({forward}`TauCeti.L2Form.finiteDimensional_ker_weakCodifferential_top`).
* *Eigenforms.* On a compact manifold an $`L^2` eigenform of $`(d^*_w)^\dagger d^*_w` is the class
  of a smooth top form $`\alpha` with $`\Delta\alpha = c \cdot \alpha`
  ({forward}`TauCeti.L2Form.exists_toL2Form_eq_of_adjointComp_weakCodifferential_eq_smul`), and
  $`L^2\Omega^m(M)` has a Hilbert basis of such eigenforms with nonnegative eigenvalues, finitely
  many below any bound
  ({forward}`TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakCodifferential_eq_smul`).

## Main results

* {forward}`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakCodifferential`: the Hodge Laplacian
  on $`L^2` top forms has compact resolvent.
* {forward}`TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakCodifferential_eq_smul`: the
  eigenform decomposition of the Hodge Laplacian on $`L^2` top forms.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (elliptic regularity and the Hodge theorem).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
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
  {m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacianTopDegree :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-! ### The distributional Laplacian and $`H^2` regularity -/

/-- *The Hodge Laplacian on $`L^2` top forms is the distributional Hodge Laplacian.* For {lean}`u`
in the domain of $`(d^*_w)^\dagger d^*_w`, the transpose of the Hodge Laplacian of test top forms
sends the functional $`\beta \mapsto \langle u, \beta \rangle` to the functional
$`\beta \mapsto \langle (d^*_w)^\dagger d^*_w u, \beta \rangle`:
$`\langle u, \Delta \beta \rangle = \langle (d^*_w)^\dagger d^*_w u, \beta \rangle` for every test
top form $`\beta`. -/
theorem localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential
    (hk : k + 1 + 0 = m)
    (u : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain) :
    BundleTest.localOperatorDualCLM (hodgeLaplacianSection o hk)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (hodgeLaplacianSection_mem_differentialOperators_two o hk))
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) =
      testPairing ((weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp u) := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  simpa only [wittenLaplacianSection_zero] using
    localOperatorDualCLM_wittenLaplacianSection_testPairing o 0 0 hk

include o in
/-- *The domain of the Hodge Laplacian on $`L^2` top forms lies in $`H^2_{\mathrm{loc}}`.* Every
{lean}`u` in the domain of $`(d^*_w)^\dagger d^*_w` is $`H^2` near every point, as a functional on
test top forms. -/
theorem isLocallySobolevAt_two_testPairing_adjointComp_weakCodifferential (hk : k + 1 + 0 = m)
    (u : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) x := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  exact fun u ↦ isLocallySobolevAt_two_testPairing_wittenLaplacian o 0 0 hk u x

/-! ### Compact resolvent -/

include o in
/-- *The Hodge Laplacian on $`L^2` top forms has compact resolvent.* On a compact oriented
Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, of
dimension $`m = k + 1`, the self-adjoint Hodge Laplacian $`(d^*_w)^\dagger d^*_w` on
$`L^2\Omega^m(M)` has compact resolvent. The weak codifferential is defined without an orientation;
one is used to show that its domain is dense. -/
theorem hasCompactResolvent_adjointComp_weakCodifferential [CompactSpace M] (hk : k + 1 + 0 = m) :
    (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.HasCompactResolvent := by
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  exact hasCompactResolvent_wittenLaplacian o 0 0 hk

include o in
/-- *The weakly coclosed $`L^2` top forms form a finite-dimensional space.* On a compact oriented
Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, of
dimension $`m = k + 1`, the kernel of the weak codifferential of $`L^2` top forms is
finite-dimensional: it is the kernel of the Hodge Laplacian $`(d^*_w)^\dagger d^*_w`, which has
compact resolvent. -/
theorem finiteDimensional_ker_weakCodifferential_top [CompactSpace M] (hk : k + 1 + 0 = m) :
    FiniteDimensional ℝ (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).ker := by
  rw [← ker_adjointComp_weakCodifferential o hk]
  exact (hasCompactResolvent_adjointComp_weakCodifferential o hk).finiteDimensional_ker

/-! ### Eigenforms -/

/-- *Eigenforms of the Hodge Laplacian on $`L^2` top forms are smooth eigenforms.* On a compact
oriented Riemannian manifold without boundary, of dimension $`m = k + 1`, if {lean}`u` lies in the
domain of $`(d^*_w)^\dagger d^*_w` and $`(d^*_w)^\dagger d^*_w u = c \cdot u`, then {lean}`u` is the
class of a smooth top form $`\alpha` with $`\Delta\alpha = c \cdot \alpha`. -/
theorem exists_toL2Form_eq_of_adjointComp_weakCodifferential_eq_smul [CompactSpace M]
    (hk : k + 1 + 0 = m)
    (u : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain) {c : ℝ}
    (hu : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp u =
      c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = u ∧
        SmoothForm.hodgeLaplacian o hk α = c • α := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  intro u hu
  simpa only [TauCeti.wittenLaplacian_zero] using
    exists_toL2Form_eq_of_wittenLaplacian_eq_smul o 0 0 hk hu

/-- *The eigenform decomposition of the Hodge Laplacian on $`L^2` top forms.* On a compact oriented
Riemannian manifold without boundary, of dimension $`m = k + 1`, the space $`L^2\Omega^m(M)` of
square-integrable top forms has a Hilbert basis $`b` of eigenforms of the Hodge Laplacian
$`(d^*_w)^\dagger d^*_w`, $`(d^*_w)^\dagger d^*_w (b(i)) = \lambda(i) \cdot b(i)`, such that

* every eigenvalue $`\lambda(i)` is nonnegative;
* for every $`C`, only finitely many $`i` have $`\lambda(i) \le C`;
* every $`b(i)` is the class of a smooth top form $`\alpha` with
  $`\Delta\alpha = \lambda(i) \cdot \alpha`.

The basis is indexed by a set of $`L^2` top forms, as in {name}`exists_hilbertBasis`. -/
theorem exists_hilbertBasis_adjointComp_weakCodifferential_eq_smul [CompactSpace M]
    (hk : k + 1 + 0 = m) :
    ∃ (s : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)))
      (b : HilbertBasis s ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) (lam : s → ℝ),
      ⇑b = ((↑) : s → L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ∧
      (∀ i, ∃ hi : b i ∈ (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain,
        (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp ⟨b i, hi⟩ = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ C : ℝ, {i | lam i ≤ C}.Finite) ∧
      ∀ i, ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
        toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
            (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = b i ∧
          SmoothForm.hodgeLaplacian o hk α = lam i • α := by
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  obtain ⟨s, b, lam, hb, hev, hlam, hfin, hsm⟩ :=
    exists_hilbertBasis_wittenLaplacian_eq_smul o 0 0 hk
  refine ⟨s, b, lam, hb, hev, hlam, hfin, fun i ↦ ?_⟩
  obtain ⟨α, hα, h⟩ := hsm i
  rw [TauCeti.wittenLaplacian_zero] at h
  exact ⟨α, hα, h⟩

end L2Form

end TauCeti
