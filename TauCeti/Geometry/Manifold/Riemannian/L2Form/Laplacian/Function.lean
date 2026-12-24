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
# The Hodge Laplacian on $`L^2` functions: compact resolvent and eigenfunctions

Let $`M` be an oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a
smooth metric, of positive dimension $`m = l + 1`. On smooth functions the Hodge Laplacian is
$`\Delta = d^* d`, and its realization on the space $`L^2\Omega^0(M)` of square-integrable functions
is $`(d_w)^\dagger d_w`, for the weak exterior derivative $`d_w` of functions
({name}`TauCeti.L2Form.weakExtDeriv`). It is self-adjoint
({name}`TauCeti.L2Form.isSelfAdjoint_adjointComp_weakExtDeriv`), and its kernel consists of the
weakly closed functions ({name}`TauCeti.L2Form.ker_adjointComp_weakExtDeriv`). This file proves the
elliptic and spectral properties that
{module}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent` and
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Eigenbasis` give in the
intermediate degrees. They are the case $`t = 0` of the results for the Witten Laplacian on $`L^2`
forms ({name}`TauCeti.L2Form.wittenLaplacian`), which is $`(d_w)^\dagger d_w` on functions at
$`t = 0` ({name}`TauCeti.L2Form.wittenLaplacian_zero_eq_adjointComp_weakExtDeriv`).

* *Distributional Laplacian.* For $`u` in the domain of $`(d_w)^\dagger d_w`, the transpose of the
  Hodge Laplacian of test functions sends the functional $`\beta \mapsto \langle u, \beta \rangle`
  to that of $`(d_w)^\dagger d_w u`
  ({forward (full := TauCeti.L2Form.localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv)}`localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv`,
  in the namespace {name}`TauCeti.L2Form`), since $`(d_w)^\dagger d_w` is self-adjoint and extends
  $`\Delta` on compactly supported smooth functions. As $`\Delta` is of Laplace type, the domain
  lies in $`H^2_{\mathrm{loc}}`
  ({forward}`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_adjointComp_weakExtDeriv`).
* *Compact resolvent.* On a compact manifold, $`(d_w)^\dagger d_w` has compact resolvent
  ({forward}`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakExtDeriv`), as the Witten Laplacian
  does ({name}`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`). In particular the weakly closed
  $`L^2` functions form a finite-dimensional space
  ({forward}`TauCeti.L2Form.finiteDimensional_ker_weakExtDeriv_zero`).
* *Eigenfunctions.* On a compact manifold an $`L^2` eigenfunction of $`(d_w)^\dagger d_w` is the
  class of a smooth function $`f` with $`\Delta f = c \cdot f`
  ({forward}`TauCeti.L2Form.exists_toL2Form_eq_of_adjointComp_weakExtDeriv_eq_smul`), and
  $`L^2\Omega^0(M)` has a Hilbert basis of such eigenfunctions with nonnegative eigenvalues,
  finitely many below any bound
  ({forward}`TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakExtDeriv_eq_smul`).

On functions $`\Delta` is the nonnegative Laplacian $`-\operatorname{div} \operatorname{grad}`
({name}`TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami`), whose eigenfunction
expansion on the scalar space
$`\operatorname{Lp}(\mathbb{R}, 2, \operatorname{riemannianVolume}(I, M))` is
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis")}`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`;
this file gives it on the form carrier $`L^2\Omega^0(M)` of the $`L^2` de Rham complex, for the
operator $`(d_w)^\dagger d_w` of that complex. The top degree is treated in
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.TopDegree`.

## Main results

* {forward}`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakExtDeriv`: the Hodge Laplacian on
  $`L^2` functions has compact resolvent.
* {forward}`TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakExtDeriv_eq_smul`: the eigenfunction
  decomposition of the Hodge Laplacian on $`L^2` functions.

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
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacianFunction :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-! ### The distributional Laplacian and $`H^2` regularity -/

/-- *The Hodge Laplacian on $`L^2` functions is the distributional Hodge Laplacian.* For {lean}`u`
in the domain of $`(d_w)^\dagger d_w`, the transpose of the Hodge Laplacian of test functions sends
the functional $`\beta \mapsto \langle u, \beta \rangle` to the functional
$`\beta \mapsto \langle (d_w)^\dagger d_w u, \beta \rangle`:
$`\langle u, \Delta \beta \rangle = \langle (d_w)^\dagger d_w u, \beta \rangle` for every test
function $`\beta`. -/
theorem localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv
    (hl : 0 + 1 + l = m) (hl' : 0 + (l + 1) = m) (u : (weakExtDeriv o hl).adjointComp.domain) :
    BundleTest.localOperatorDualCLM (hodgeLaplacianSection o hl')
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (hodgeLaplacianSection_mem_differentialOperators_two o hl'))
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) =
      testPairing ((weakExtDeriv o hl).adjointComp u) := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 hl']
  simpa only [wittenLaplacianSection_zero] using
    localOperatorDualCLM_wittenLaplacianSection_testPairing o 0 0 hl'

/-- *The domain of the Hodge Laplacian on $`L^2` functions lies in $`H^2_{\mathrm{loc}}`.* Every
{lean}`u` in the domain of $`(d_w)^\dagger d_w` is $`H^2` near every point, as a functional on test
functions. -/
theorem isLocallySobolevAt_two_testPairing_adjointComp_weakExtDeriv (hl : 0 + 1 + l = m)
    (u : (weakExtDeriv o hl).adjointComp.domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) x := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  exact fun u ↦ isLocallySobolevAt_two_testPairing_wittenLaplacian o 0 0 _ u x

/-! ### Compact resolvent -/

/-- *The Hodge Laplacian on $`L^2` functions has compact resolvent.* On a compact oriented
Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, of
dimension $`m = l + 1`, the self-adjoint Hodge Laplacian $`(d_w)^\dagger d_w` on $`L^2\Omega^0(M)`
has compact resolvent. -/
theorem hasCompactResolvent_adjointComp_weakExtDeriv [CompactSpace M] (hl : 0 + 1 + l = m) :
    (weakExtDeriv o hl).adjointComp.HasCompactResolvent := by
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  exact hasCompactResolvent_wittenLaplacian o 0 0 _

/-- *The weakly closed $`L^2` functions form a finite-dimensional space.* On a compact oriented
Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, of
dimension $`m = l + 1`, the kernel of the weak exterior derivative of $`L^2` functions is
finite-dimensional: it is the kernel of the Hodge Laplacian $`(d_w)^\dagger d_w`, which has compact
resolvent. -/
theorem finiteDimensional_ker_weakExtDeriv_zero [CompactSpace M] (hl : 0 + 1 + l = m) :
    FiniteDimensional ℝ (weakExtDeriv o hl).ker := by
  rw [← ker_adjointComp_weakExtDeriv o hl]
  exact (hasCompactResolvent_adjointComp_weakExtDeriv o hl).finiteDimensional_ker

/-! ### Eigenfunctions -/

/-- *Eigenfunctions of the Hodge Laplacian on $`L^2` functions are smooth eigenfunctions.* On a
compact oriented Riemannian manifold without boundary, if {lean}`u` lies in the domain of
$`(d_w)^\dagger d_w` and $`(d_w)^\dagger d_w u = c \cdot u`, then {lean}`u` is the class of a smooth
function $`f` with $`\Delta f = c \cdot f`. -/
theorem exists_toL2Form_eq_of_adjointComp_weakExtDeriv_eq_smul [CompactSpace M]
    (hl : 0 + 1 + l = m) (u : (weakExtDeriv o hl).adjointComp.domain) {c : ℝ}
    (hu : (weakExtDeriv o hl).adjointComp u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) :
    ∃ f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
      toL2Form 𝓘(ℝ, CoordinateSpace n) M 0 (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) = u ∧
        SmoothForm.hodgeLaplacian o (by omega : 0 + (l + 1) = m) f = c • f := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  intro u hu
  simpa only [TauCeti.wittenLaplacian_zero] using
    exists_toL2Form_eq_of_wittenLaplacian_eq_smul o 0 0 _ hu

/-- *The eigenfunction decomposition of the Hodge Laplacian on $`L^2` functions.* On a compact
oriented Riemannian manifold without boundary, of dimension $`m = l + 1`, the space
$`L^2\Omega^0(M)` of square-integrable functions has a Hilbert basis $`b` of eigenfunctions of the
Hodge Laplacian $`(d_w)^\dagger d_w`, $`(d_w)^\dagger d_w (b(i)) = \lambda(i) \cdot b(i)`, such that

* every eigenvalue $`\lambda(i)` is nonnegative;
* for every $`C`, only finitely many $`i` have $`\lambda(i) \le C`;
* every $`b(i)` is the class of a smooth function $`f` with $`\Delta f = \lambda(i) \cdot f`.

The basis is indexed by a set of $`L^2` functions, as in {name}`exists_hilbertBasis`. -/
theorem exists_hilbertBasis_adjointComp_weakExtDeriv_eq_smul [CompactSpace M]
    (hl : 0 + 1 + l = m) :
    ∃ (s : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M 0))
      (b : HilbertBasis s ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) (lam : s → ℝ),
      ⇑b = ((↑) : s → L2Form 𝓘(ℝ, CoordinateSpace n) M 0) ∧
      (∀ i, ∃ hi : b i ∈ (weakExtDeriv o hl).adjointComp.domain,
        (weakExtDeriv o hl).adjointComp ⟨b i, hi⟩ = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ C : ℝ, {i | lam i ≤ C}.Finite) ∧
      ∀ i, ∃ f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
        toL2Form 𝓘(ℝ, CoordinateSpace n) M 0 (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) =
            b i ∧
          SmoothForm.hodgeLaplacian o (by omega : 0 + (l + 1) = m) f = lam i • f := by
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  obtain ⟨s, b, lam, hb, hev, hlam, hfin, hsm⟩ :=
    exists_hilbertBasis_wittenLaplacian_eq_smul o 0 0 (by omega : 0 + (l + 1) = m)
  refine ⟨s, b, lam, hb, hev, hlam, hfin, fun i ↦ ?_⟩
  obtain ⟨g, hg, h⟩ := hsm i
  rw [TauCeti.wittenLaplacian_zero] at h
  exact ⟨g, hg, h⟩

end L2Form

end TauCeti
