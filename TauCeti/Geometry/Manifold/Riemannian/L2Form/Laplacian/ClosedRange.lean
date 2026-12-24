/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.ClosedRange
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.HodgeDecomposition
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge–Kodaira decomposition of $`L^2` forms on a compact manifold has closed summands

Let $`M` be a compact oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`,
with a smooth metric, of dimension $`m = k + 2 + l`. On any oriented boundaryless manifold the space
$`L^2\Omega^{k+1}(M)` of square-integrable $`(k + 1)`-forms splits as the orthogonal sum

$`L^2\Omega^{k+1}(M) = \operatorname{closure}(d(\Omega_c^k)) \oplus \mathcal{H}^{k+1} \oplus \operatorname{closure}(d^*(\Omega_c^{k+2}))`

({name}`TauCeti.L2Form.topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range`).
This file shows that on a compact manifold the closures are attained: they are the ranges of the
closed operators

* $`D = (d^*_w)^\dagger`, the closure of the exterior derivative of smooth $`k`-forms, the adjoint
  of the weak codifferential $`d^*_w` ({name}`TauCeti.L2Form.weakCodifferential`);
* $`\delta = (d_w)^\dagger`, the closure of the codifferential of smooth $`(k + 2)`-forms, the
  adjoint of the weak exterior derivative $`d_w` ({name}`TauCeti.L2Form.weakExtDeriv`).

So every $`L^2` form is $`D \alpha + h + \delta \beta` for $`L^2` forms $`\alpha` in the domain of
$`D` and $`\beta` in the domain of $`\delta` and a weakly closed and weakly coclosed form $`h`
({forward (full := TauCeti.L2Form.range_adjoint_weakCodifferential_sup_harmonicSpace_sup_range_adjoint_weakExtDeriv)}`range_adjoint_weakCodifferential_sup_harmonicSpace_sup_range_adjoint_weakExtDeriv`,
in the namespace {name}`TauCeti.L2Form`), and every weakly closed $`L^2` form is $`D \alpha + h`
({forward}`TauCeti.L2Form.range_adjoint_weakCodifferential_sup_harmonicSpace`): the $`L^2`
cohomology $`\ker d_w / \operatorname{range} D` is represented by the finite-dimensional space of
$`L^2` harmonic forms ({name}`TauCeti.L2Form.finiteDimensional_harmonicSpace`), with no closure
taken.

The input is that the Hodge Laplacian $`\Delta` on $`L^2` forms has compact resolvent
({name}`TauCeti.L2Form.hasCompactResolvent_hodgeLaplacian`), so that its range is closed
({name}`LinearPMap.HasCompactResolvent.isClosed_range`,
{forward}`TauCeti.L2Form.isClosed_range_hodgeLaplacian`), and that range is the orthogonal
complement of the harmonic space ({forward}`TauCeti.L2Form.range_hodgeLaplacian`). $`\Delta` is the
Laplacian of the Hilbert complex formed by the exterior derivative of compactly supported smooth
$`k`-forms and the weak exterior derivative of $`(k + 1)`-forms. In a Hilbert complex whose
Laplacian has closed range, the closure of the first map, its adjoint, the second map and its
adjoint all have closed range
({module}`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.ClosedRange`). In particular
the weak exterior derivative and the weak codifferential have closed ranges
({forward}`TauCeti.L2Form.isClosed_range_weakExtDeriv`,
{forward}`TauCeti.L2Form.isClosed_range_weakCodifferential`).

## Main results

All in the namespace {name}`TauCeti.L2Form`:

* {forward (full := TauCeti.L2Form.isClosed_range_hodgeLaplacian)}`isClosed_range_hodgeLaplacian`,
  {forward (full := TauCeti.L2Form.range_hodgeLaplacian)}`range_hodgeLaplacian`: the Hodge Laplacian
  has closed range, the orthogonal complement of the $`L^2` harmonic space, so $`\Delta u = f` is
  solvable exactly when $`f` is orthogonal to the harmonic forms.
* {forward (full := TauCeti.L2Form.range_adjoint_weakCodifferential_eq_topologicalClosure_range)}`range_adjoint_weakCodifferential_eq_topologicalClosure_range`,
  {forward (full := TauCeti.L2Form.range_adjoint_weakExtDeriv_eq_topologicalClosure_range)}`range_adjoint_weakExtDeriv_eq_topologicalClosure_range`:
  the closures of the exterior derivatives and of the codifferentials of smooth forms are the ranges
  of $`D` and $`\delta`.
* {forward (full := TauCeti.L2Form.isClosed_range_weakExtDeriv)}`isClosed_range_weakExtDeriv`,
  {forward (full := TauCeti.L2Form.isClosed_range_weakCodifferential)}`isClosed_range_weakCodifferential`:
  the weak exterior derivative and the weak codifferential have closed ranges.
* {forward (full := TauCeti.L2Form.range_adjoint_weakCodifferential_sup_harmonicSpace)}`range_adjoint_weakCodifferential_sup_harmonicSpace`,
  {forward (full := TauCeti.L2Form.range_adjoint_weakCodifferential_sup_harmonicSpace_sup_range_adjoint_weakExtDeriv)}`range_adjoint_weakCodifferential_sup_harmonicSpace_sup_range_adjoint_weakExtDeriv`:
  the Hodge–Kodaira decomposition without closures.

## References

* M. P. Gaffney, _Hilbert space methods in the theory of harmonic integrals_, Trans. Amer. Math.
  Soc. 78 (1955), 426–444.
* J. Brüning, M. Lesch, _Hilbert complexes_, J. Funct. Anal. 108 (1992), §2.
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace LinearPMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceClosedRange :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

variable {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m)

/-- *The Hodge Laplacian on $`L^2` forms has closed range.* On a compact oriented Riemannian
manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, the Hodge Laplacian on
$`L^2\Omega^{k+1}(M)` has closed range, since it has compact resolvent. -/
theorem isClosed_range_hodgeLaplacian :
    IsClosed (LinearMap.range (hodgeLaplacian o hkl).toFun :
      Set (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :=
  (hasCompactResolvent_hodgeLaplacian o hkl).isClosed_range

/-- *Solvability of $`\Delta u = f` for $`L^2` forms.* On a compact oriented Riemannian manifold
without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, the range of the Hodge
Laplacian on $`L^2\Omega^{k+1}(M)` is the orthogonal complement of the $`L^2` harmonic space:
$`\Delta u = f` has a solution exactly when $`f` is orthogonal to every weakly closed and weakly
coclosed form. -/
theorem range_hodgeLaplacian :
    LinearMap.range (hodgeLaplacian o hkl).toFun = (harmonicSpace o hkl)ᗮ := by
  rw [← ker_hodgeLaplacian o hkl]
  exact (isSelfAdjoint_hodgeLaplacian o hkl).range_eq_orthogonal_ker
    (isClosed_range_hodgeLaplacian o hkl)

/-- {name}`L2Form.isClosed_range_hodgeLaplacian`, stated for the Laplacian of the Hilbert complex
formed by the exterior derivative of compactly supported smooth {lean}`k`-forms and the weak
exterior derivative, as the Hilbert-complex lemmas take it. -/
private theorem isClosed_range_hodgeLaplacian_toL2Operator :
    IsClosed (LinearMap.range (LinearPMap.hodgeLaplacian
      (toL2Operator (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k))
      (weakExtDeriv o hkl)).toFun : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) := by
  rw [LinearPMap.hodgeLaplacian_def, ← weakCodifferential_def, ← hodgeLaplacian_def o hkl]
  exact isClosed_range_hodgeLaplacian o hkl

include o hkl in
/-- *The closure of $`d` has closed range.* On a compact oriented Riemannian manifold without
boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, the closure of the exterior derivatives
of smooth {lean}`k`-forms in $`L^2\Omega^{k+1}(M)` is the range of the closure
$`D = (d^*_w)^\dagger` of the exterior derivative, the adjoint of the weak codifferential. -/
theorem range_adjoint_weakCodifferential_eq_topologicalClosure_range :
    LinearMap.range (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k)†.toFun =
      (LinearMap.range (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
        compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k)).topologicalClosure := by
  rw [← range_toL2Operator, weakCodifferential_def]
  open _root_.LinearPMap in
  exact range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian
    (dense_domain_toL2Operator (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k))
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)
    (isClosed_range_hodgeLaplacian_toL2Operator o hkl)

/-- *The closure of $`d^*` has closed range.* On a compact oriented Riemannian manifold without
boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, the closure of the codifferentials of
smooth $`(k + 2)`-forms in $`L^2\Omega^{k+1}(M)` is the range of the closure
$`\delta = (d_w)^\dagger` of the codifferential, the adjoint of the weak exterior derivative. -/
theorem range_adjoint_weakExtDeriv_eq_topologicalClosure_range :
    LinearMap.range (weakExtDeriv o hkl)†.toFun =
      (LinearMap.range (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
        codifferential o hkl)).topologicalClosure := by
  rw [← (LinearPMap.isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian
      (dense_domain_toL2Operator (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k))
      (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
      (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)
      (isClosed_range_hodgeLaplacian_toL2Operator o hkl)).submodule_topologicalClosure_eq,
    LinearPMap.topologicalClosure_range_adjoint_eq_orthogonal_ker (isClosed_weakExtDeriv o hkl)
      (dense_domain_weakExtDeriv o hkl), ker_weakExtDeriv,
    Submodule.orthogonal_orthogonal_eq_closure]

/-- *The weak exterior derivative has closed range.* On a compact oriented Riemannian manifold
without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, the weak exterior derivative
$`L^2\Omega^{k+1}(M) \to L^2\Omega^{k+2}(M)` has closed range. -/
theorem isClosed_range_weakExtDeriv :
    IsClosed (LinearMap.range (weakExtDeriv o hkl).toFun :
      Set (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1 + 1))) :=
  LinearPMap.isClosed_range_right_of_isClosed_range_hodgeLaplacian
    (dense_domain_toL2Operator (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k))
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)
    (isClosed_range_hodgeLaplacian_toL2Operator o hkl)

include o hkl in
/-- *The weak codifferential has closed range.* On a compact oriented Riemannian manifold
without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, the weak codifferential
$`L^2\Omega^{k+1}(M) \to L^2\Omega^k(M)` has closed range. -/
theorem isClosed_range_weakCodifferential :
    IsClosed (LinearMap.range (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).toFun :
      Set (L2Form 𝓘(ℝ, CoordinateSpace n) M k)) := by
  rw [weakCodifferential_def]
  exact LinearPMap.isClosed_range_adjoint_left_of_isClosed_range_hodgeLaplacian
    (dense_domain_toL2Operator (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k))
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)
    (isClosed_range_hodgeLaplacian_toL2Operator o hkl)

/-- *The Hodge–Kodaira decomposition of weakly closed forms, without closure.* On a compact oriented
Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, every
weakly closed $`L^2` $`(k + 1)`-form is $`D \alpha + h` for an $`L^2` form $`\alpha` in the domain
of the closure $`D` of the exterior derivative and a weakly closed and weakly coclosed form $`h`. -/
theorem range_adjoint_weakCodifferential_sup_harmonicSpace :
    LinearMap.range (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k)†.toFun ⊔
        harmonicSpace o hkl = (weakExtDeriv o hkl).ker := by
  rw [harmonicSpace_def, weakCodifferential_def, ← LinearPMap.harmonicSpace_def]
  exact LinearPMap.range_adjoint_adjoint_sup_harmonicSpace_of_isClosed_range_hodgeLaplacian
    (dense_domain_toL2Operator (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k))
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)
    (isClosed_range_hodgeLaplacian_toL2Operator o hkl)

/-- *The Hodge–Kodaira decomposition without closures.* On a compact oriented Riemannian manifold
without boundary, modelled on $`\mathbb{R}^n`, with a smooth metric, every $`L^2` $`(k + 1)`-form is
$`D \alpha + h + \delta \beta` for an $`L^2` form $`\alpha` in the domain of the closure $`D` of the
exterior derivative, a weakly closed and weakly coclosed form $`h`, and an $`L^2` form $`\beta` in
the domain of the closure $`\delta` of the codifferential. The three summands are pairwise
orthogonal. -/
theorem range_adjoint_weakCodifferential_sup_harmonicSpace_sup_range_adjoint_weakExtDeriv :
    LinearMap.range (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k)†.toFun ⊔
        harmonicSpace o hkl ⊔ LinearMap.range (weakExtDeriv o hkl)†.toFun = ⊤ := by
  rw [harmonicSpace_def, weakCodifferential_def, ← LinearPMap.harmonicSpace_def]
  open _root_.LinearPMap in
  exact range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian
    (dense_domain_toL2Operator (compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k))
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)
    (isClosed_range_hodgeLaplacian_toL2Operator o hkl)

end L2Form

end TauCeti
