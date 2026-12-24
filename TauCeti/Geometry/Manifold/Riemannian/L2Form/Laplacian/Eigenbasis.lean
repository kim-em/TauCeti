/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenform decomposition of the Hodge Laplacian

Let $`M` be a compact oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`,
with a smooth metric, of dimension $`m = k + 2 + l`, and let $`\Delta` be the self-adjoint Hodge
Laplacian on the space $`L^2\Omega^{k+1}(M)` of square-integrable $`(k + 1)`-forms
({name}`TauCeti.L2Form.hodgeLaplacian`). This file proves that $`L^2\Omega^{k+1}(M)` has a Hilbert
basis of smooth eigenforms of $`\Delta`, whose eigenvalues are nonnegative and have no finite
accumulation point ({forward}`TauCeti.L2Form.exists_hilbertBasis_hodgeLaplacian_eq_smul`). This is
the spectral decomposition of the Hodge Laplacian; its eigenforms for the eigenvalue $`0` are the
harmonic forms ({name}`TauCeti.L2Form.ker_hodgeLaplacian`).

* *The eigenbasis.* $`\Delta` is self-adjoint ({name}`TauCeti.L2Form.isSelfAdjoint_hodgeLaplacian`),
  $`-1` lies in its resolvent set, and the resolvent there is compact
  ({name}`TauCeti.L2Form.hasCompactResolvent_hodgeLaplacian`). A self-adjoint operator whose
  resolvent is compact at a real point has a Hilbert basis of eigenvectors in its domain
  ({name}`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent`).
* *The eigenvalues.* They are nonnegative since $`\langle \Delta u, u \rangle \ge 0`
  ({name}`TauCeti.L2Form.inner_hodgeLaplacian_self_nonneg`), and only finitely many basis vectors
  have eigenvalue at most any given bound, since the resolvent is compact
  ({name}`LinearPMap.HasCompactResolvent.finite_setOf_le`).
* *Smoothness.* If $`\Delta u = c u` and $`u` is $`H^s` near a point, then so is $`\Delta u`, so
  $`u` is $`H^{s + 2}` there by elliptic regularity
  ({name}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian`). Starting from $`H^0`,
  an eigenform is $`H^s` near every point for every real $`s`
  ({name}`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul`), so it agrees
  almost everywhere with a smooth form
  ({name}`TauCeti.L2Form.exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul`). On a compact manifold
  it is the class of a smooth form $`\alpha` with $`\Delta\alpha = c \alpha`
  ({name}`TauCeti.L2Form.exists_toL2Form_eq_of_hodgeLaplacian_eq_smul`).

## Main results

* {forward}`TauCeti.L2Form.exists_hilbertBasis_hodgeLaplacian_eq_smul`: the eigenform decomposition,
  a Hilbert basis of $`L^2\Omega^{k+1}(M)` of smooth eigenforms of $`\Delta` with nonnegative
  eigenvalues, finitely many of them below any bound.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (elliptic regularity and the Hodge theorem).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics IV: Analysis of Operators_,
  §XIII.14 (operators with compact resolvent).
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

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacianEigenbasis :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-! ### The eigenform decomposition -/

/-- *The eigenform decomposition of the Hodge Laplacian.* On a compact oriented Riemannian manifold
without boundary, the space $`L^2\Omega^{k+1}(M)` of square-integrable $`(k + 1)`-forms in an
intermediate degree has a Hilbert basis $`b` of eigenforms of the Hodge Laplacian,
$`\Delta(b(i)) = \lambda(i) \cdot b(i)`, such that

* every eigenvalue $`\lambda(i)` is nonnegative;
* for every $`C`, only finitely many $`i` have $`\lambda(i) \le C`;
* every $`b(i)` is the class of a smooth form $`\alpha` with
  $`\Delta\alpha = \lambda(i) \cdot \alpha`.

The basis is indexed by a set of $`L^2` forms, as in {name}`exists_hilbertBasis`. -/
theorem exists_hilbertBasis_hodgeLaplacian_eq_smul [CompactSpace M] (hkl : k + 1 + 1 + l = m) :
    ∃ (s : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)))
      (b : HilbertBasis s ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) (lam : s → ℝ),
      ⇑b = ((↑) : s → L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ∧
      (∀ i, ∃ hi : b i ∈ (hodgeLaplacian o hkl).domain,
        hodgeLaplacian o hkl ⟨b i, hi⟩ = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ C : ℝ, {i | lam i ≤ C}.Finite) ∧
      ∀ i, ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
        toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
            (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = b i ∧
          SmoothForm.hodgeLaplacian o (by omega : k + 1 + (l + 1) = m) α = lam i • α := by
  have hz := neg_one_mem_continuousResolventSet_hodgeLaplacian o hkl
  have hc := hasCompactResolvent_hodgeLaplacian o hkl
  obtain ⟨s, b, lam, hb, hev⟩ := (isSelfAdjoint_hodgeLaplacian o hkl)
    |>.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent hz (by simp)
      (hc.isCompactOperator_resolvent hz)
  have hev' (i : s) : ∃ hi : b i ∈ (hodgeLaplacian o hkl).domain,
      hodgeLaplacian o hkl ⟨b i, hi⟩ = lam i • b i := by
    simpa using hev i
  -- The eigenvalues are nonnegative: `λ i = ⟪Δ (b i), b i⟫ ≥ 0`, as `‖b i‖ = 1`.
  have hlam (i : s) : 0 ≤ lam i := by
    obtain ⟨hi, h⟩ := hev' i
    have h' := inner_hodgeLaplacian_self_nonneg o hkl ⟨b i, hi⟩
    rwa [h, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at h'
  refine ⟨s, b, lam, hb, hev', hlam, hc.finite_setOf_le b hev hlam, fun i ↦ ?_⟩
  obtain ⟨hi, h⟩ := hev' i
  exact exists_toL2Form_eq_of_hodgeLaplacian_eq_smul o hkl ⟨b i, hi⟩ h

end L2Form

end TauCeti
