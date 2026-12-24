/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Euclidean
public import TauCeti.Geometry.Manifold.SmoothSingular.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals over oriented simplices and integrals of top forms

Let $`N` be a manifold of dimension $`p` with an orientation $`o`, and let $`\sigma` be a smooth
singular $`p`-simplex of $`N`. Suppose that $`\sigma` is the restriction to the full-dimensional
simplex $`\Delta^p \subseteq \mathbb{R}^p` of a map $`g : \mathbb{R}^p \to N` which, on an open
neighbourhood $`U` of $`\Delta^p`, is an open embedding preserving orientation from the standard
orientation of $`\mathbb{R}^p` ({forward_lean}`TauCeti.Manifold.Orientation.euclideanSpace p`) to
$`o`. Then for every integrable top form $`\varphi` supported in $`\sigma(\Delta^p)`, for instance a
continuous one, the integral of $`\varphi` over the simplex is the integral of $`\varphi` over the
oriented manifold:

$`\int_{\sigma} \varphi = \int_N \varphi`

({forward}`TauCeti.SmoothSimplex.integral_eq_integralTopForm`). Both sides are integrals over
$`\Delta^p` of the pullback $`g^*\varphi` evaluated on the standard basis: the left side by
definition, and the right side by {name}`TauCeti.integralTopForm_eq_setIntegral_mpullback`, the
change of variables along the open embedding $`U \to N`. For an orientation-reversing $`g` the two
sides differ by a sign ({forward}`TauCeti.SmoothSimplex.integral_eq_neg_integralTopForm`).

This is the local identity in the comparison of integration of top forms with the pairing of
de Rham classes against fundamental classes: a top form supported in the interior of a positively
oriented simplex of an oriented chart integrates over that simplex to its integral over the
manifold.

## Main results

* {forward}`TauCeti.SmoothSimplex.integral_eq_integralTopForm`:
  $`\int_{\sigma} \varphi = \int_N \varphi` for an orientation-preserving simplex.
* {forward}`TauCeti.SmoothSimplex.integral_eq_neg_integralTopForm`:
  $`\int_{\sigma} \varphi = -\int_N \varphi` for an orientation-reversing simplex.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 16 (integration of top forms)
  and Chapter 18 (integration over smooth chains).
-/

public section

noncomputable section

open MeasureTheory Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti

namespace SmoothSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I 1 N] {p : ℕ}

/-- *The integral over an oriented simplex is the integral over the manifold.* Let {lean}`σ` be a
smooth {lean}`p`-simplex of a {lean}`p`-dimensional manifold {lean}`N` oriented by {lean}`o`, which
is the restriction to $`\Delta^p` of a map $`g : \mathbb{R}^p \to N` that is an open embedding on an
open neighbourhood {lean}`U` of $`\Delta^p` and preserves orientation there from the standard
orientation of $`\mathbb{R}^p`. Then every integrable top form supported in $`g(\Delta^p)`, for
instance a continuous one, has the same integral over {lean}`σ` as over {lean}`N`:
$`\int_{\sigma} \varphi = \int_N \varphi`. -/
theorem integral_eq_integralTopForm (o : Manifold.Orientation I N (Fin p))
    (σ : SmoothSimplex I N p) {U : Opens (EuclideanSpace ℝ (Fin p))} (hU : fullSimplex p ⊆ U)
    {g : EuclideanSpace ℝ (Fin p) → N} (hgσ : ∀ x : fullSimplex p, g x = σ.toContinuousMap x)
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin p))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace p) o g x)
    {φ : RoughForm I N ℝ p} (hφ : IntegrableTopForm φ)
    (hsupp : _root_.tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) φ ⊆ g '' fullSimplex p) :
    σ.integral φ = integralTopForm o φ := by
  rw [integralTopForm_eq_setIntegral_mpullback o (isClosed_fullSimplex p) hU hg ho hφ hsupp,
    σ.integral_eq_setIntegral_mpullback φ hgσ fun x hx ↦
      mdifferentiableAt_of_isInvertible_mfderiv (ho x (hU hx)).isInvertible_mfderiv]

/-- For a simplex given on a neighbourhood of $`\Delta^p` by an orientation-reversing open
embedding, the integral over the simplex of an integrable top form supported in its image is minus
the integral over the manifold: $`\int_{\sigma} \varphi = -\int_N \varphi`. -/
theorem integral_eq_neg_integralTopForm (o : Manifold.Orientation I N (Fin p))
    (σ : SmoothSimplex I N p) {U : Opens (EuclideanSpace ℝ (Fin p))} (hU : fullSimplex p ⊆ U)
    {g : EuclideanSpace ℝ (Fin p) → N} (hgσ : ∀ x : fullSimplex p, g x = σ.toContinuousMap x)
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin p))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationReversingAt
      (Manifold.Orientation.euclideanSpace p) o g x)
    {φ : RoughForm I N ℝ p} (hφ : IntegrableTopForm φ)
    (hsupp : _root_.tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) φ ⊆ g '' fullSimplex p) :
    σ.integral φ = -integralTopForm o φ := by
  rw [← integralTopForm_neg]
  exact σ.integral_eq_integralTopForm (-o) hU hgσ hg
    (fun x hx ↦ (Manifold.Orientation.isOrientationPreservingAt_neg_right _ o g x).2 (ho x hx))
    hφ hsupp

end SmoothSimplex

end TauCeti
