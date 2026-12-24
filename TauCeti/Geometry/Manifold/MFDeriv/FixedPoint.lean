/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.DiscreteSubset
import TauCeti.Geometry.Manifold.ExtChartAt.PuncturedNhds
import scripts.DocRoles

set_option doc.verso true

/-!
# Nondegenerate fixed points of maps of manifolds

A fixed point $`x` of a map $`f : M \to M` is *nondegenerate*
({forward}`TauCeti.IsNondegenerateFixedPt`) when $`f` is differentiable at $`x` and $`1` is not an
eigenvalue of its differential $`df_x : T_x M \to T_x M`: the only tangent vector fixed by $`df_x`
is zero. In finite dimensions this says that $`df_x - 1` is invertible, or that the graph of $`f`
meets the diagonal of $`M \times M` transversally at $`(x, x)`. For the time-one map of a
time-dependent Hamiltonian this is the nondegeneracy of a 1-periodic orbit, the hypothesis under
which the orbits generate the Hamiltonian Floer complex.

When $`M` is modelled on a finite-dimensional space over a complete field, a nondegenerate fixed
point is isolated among the fixed points
({forward}`TauCeti.IsNondegenerateFixedPt.eventually_not_isFixedPt`): in a chart at $`x` the
coordinate expression $`g` of $`f` has $`g - \operatorname{id}` with injective derivative at $`x`,
so $`g z \ne z` for $`z \ne x` close to $`x`, because an injective linear map of a
finite-dimensional space is bounded below. Without finite dimensionality, injectivity of $`df_x - 1`
does not imply isolation. The argument is carried out within the range of the model with corners, so
it also applies at boundary points. Consequently a compact set of nondegenerate fixed points is
discrete, hence finite ({forward}`IsCompact.finite_of_isNondegenerateFixedPt`). In particular a
continuous self-map of such a compact manifold all of whose fixed points are nondegenerate has only
finitely many fixed points ({forward}`TauCeti.finite_fixedPoints_of_isNondegenerateFixedPt`), since
its fixed-point set is closed, hence compact.

Nondegeneracy is invariant under conjugation by a diffeomorphism
({forward}`Diffeomorph.isNondegenerateFixedPt_iff_of_semiconj`): if $`\Phi \circ f = g \circ \Phi`,
the differential of $`\Phi` at $`x` identifies the vectors fixed by $`df_x` with those fixed by
$`dg_{\Phi x}`. The same holds through a partial diffeomorphism $`\kappa`, such as a chart: if
$`g = \kappa^{-1} \circ G \circ \kappa` near $`x` and $`\kappa x` is a nondegenerate fixed point of
$`G`, then $`x` is one of $`g`
({forward}`PartialDiffeomorph.isNondegenerateFixedPt_of_eventuallyEq_symm_comp`).

At a fixed point the differential of $`f^n` is $`(df_x)^n`, so $`x` is a nondegenerate fixed point
of $`f^n` exactly when $`(df_x)^n` fixes no nonzero vector. For a periodic point of period $`k`, the
differential of $`f^k` is the return map of its orbit, and its $`m`-th power is the return map of
the $`m`-fold cover. A map is nondegenerate up to period $`N`
({forward}`TauCeti.IsNondegenerateUpToPeriod`) when every periodic orbit of period at most $`N` is
nondegenerate. On a compact manifold such a map has finitely many periodic points of each period at
most $`N`. A vector with $`D(v) = -v` is fixed by $`D^2`, so nondegeneracy up to period $`2 \cdot N`
excludes both eigenvalues $`1` and $`-1` from the return maps of all covers of period at most $`N`.

The differential $`df_x` at a fixed point $`x` maps $`T_x M` to $`T_{f x} M`; transporting its
target along $`f(x) = x` makes it an endomorphism of $`T_x M`, the *fixed-point derivative*
{forward}`TauCeti.fixedPointDerivative`. Over $`\mathbb{R}`, on a manifold without boundary, the
sign of $`\det (1 - df_x)` is the local contribution of a nondegenerate fixed point to the Lefschetz
fixed-point formula; at a boundary fixed point this identification can fail. When $`f` is
differentiable at $`x`, the fixed-point derivative of $`f^n` at $`x` is the $`n`-th power of that of
$`f` ({forward}`TauCeti.fixedPointDerivative_iterate`), and in finite dimensions $`x` is a
nondegenerate fixed point exactly when $`\det (1 - df_x) \ne 0`
({forward}`TauCeti.isNondegenerateFixedPt_iff_det_id_sub_ne_zero`). Without differentiability
{name}`mfderiv` is zero, so then $`\det (1 - df_x) = 1` although $`x` is not nondegenerate. Read in
the extended chart at any point $`x'` whose chart contains $`x`, the derivative of $`f` at the fixed
point is $`df_x` conjugated by the derivative of the transition map
({name}`ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`), so $`\det (1 - df_x)` can be
computed in any chart, also on manifolds with boundary or corners
({forward}`TauCeti.det_id_sub_fderivWithin_extChartAt_comp_extChartAt_symm`).

The determinant $`\det (1 - df_x)`, with $`df_x` read by {name}`mfderiv` in the charts at $`x` and
$`f(x)`, is the *fixed-point determinant* {forward}`TauCeti.fixedPointDet` of $`I`, $`f` and $`x`,
defined at every point; over $`\mathbb{R}` the *Lefschetz sign* {forward}`TauCeti.fixedPointSign` of
$`I`, $`f` and $`x` is $`1` when it is positive and $`-1` otherwise. At a nondegenerate fixed point
the Lefschetz sign is $`\operatorname{sgn} \det (1 - df_x)`
({forward}`TauCeti.fixedPointSign_eq_sign`), the contribution of the fixed point to the Lefschetz
fixed-point formula
$`\sum_x \operatorname{sgn} \det (1 - df_x) = \sum_i (-1)^i \operatorname{tr} (f_* \mid H_i(M; \mathbb{Q}))`
and the local fixed-point index of $`f` at $`x` read in a chart
({name (scope := "TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic")}`ContinuousMap.localFixedPointIndex_eq_sign_det`).
With this convention a fixed point at which every eigenvalue of $`df_x` has modulus less than $`1`
(a hyperbolic attracting fixed point) has sign $`1`; a degenerate attracting fixed point, such as
$`0` for $`x \mapsto x - x^3` on $`\mathbb{R}`, has {forward}`TauCeti.fixedPointDet` equal to $`0`
and sign $`-1`. At a fixed point {forward (full := TauCeti.fixedPointDet)}`fixedPointDet` is
computed from the fixed-point derivative
({forward}`TauCeti.fixedPointDet_eq_det_id_sub_fixedPointDerivative`). So, when $`f` is continuous
at $`x` and $`M` is a $`C^1` manifold, it can be computed in any chart
({forward}`TauCeti.fixedPointDet_eq_det_id_sub_fderivWithin_extChartAt`). When $`f` is
differentiable at $`x`, it is $`\det (1 - D^n)` for $`f^n`
({forward}`TauCeti.fixedPointDet_iterate`), and if moreover the model space is finite-dimensional,
it is nonzero exactly when $`x` is a nondegenerate fixed point
({forward}`TauCeti.fixedPointDet_ne_zero_iff`). Conjugation by a diffeomorphism preserves it,
whether or not the diffeomorphism preserves an orientation
({forward}`Diffeomorph.fixedPointDet_eq_of_semiconj`). On a zero-dimensional manifold every point
has $`\operatorname{fixedPointDet}(I, f, x) = 1` and Lefschetz sign $`1`. Along the iterates of a
fixed point, the Lefschetz signs form a geometric sequence
({forward}`TauCeti.fixedPointSign_iterate_succ`): if $`f` is differentiable at $`x` and $`x` is a
nondegenerate fixed point of {forward_lean}`f^[k + 1]`, then
$`\operatorname{sgn} \det (1 - D^{k + 1}) = \operatorname{sgn} \det (1 - D) \cdot ((-1)^i_-)^k`,
where $`i_-` counts the real eigenvalues of $`D` below $`-1`. The signs themselves are read off the
eigenvalues ({forward}`TauCeti.fixedPointSign_iterate`): if $`f` is differentiable at the fixed
point $`x` and $`\operatorname{fixedPointDet}(I, f^k, x) \ne 0`, the Lefschetz sign of $`f^k` at
$`x` is $`(-1)^i_+ \cdot (-1)^{(k + 1) \cdot i_-}`, where $`i_+` counts the real eigenvalues of $`D`
above $`1`, both with algebraic multiplicity. At a nondegenerate fixed point it is $`(-1)^i_+`
({forward}`TauCeti.IsNondegenerateFixedPt.fixedPointSign_eq`).

## Main definitions

* {forward}`TauCeti.IsNondegenerateFixedPt` (of $`I`, $`f` and $`x`): $`x` is a fixed point of $`f`,
  $`f` is differentiable at $`x`, and $`df_x` fixes no nonzero tangent vector.
* {forward}`TauCeti.IsNondegenerateUpToPeriod` (of $`I`, $`f` and $`N`): every periodic point of
  positive period $`k \le N` is a nondegenerate fixed point of $`f^k`.
* {forward}`TauCeti.fixedPointDerivative` (of $`I`, $`f` and $`x`): the differential of $`f` at a
  fixed point $`x`, as an endomorphism of $`T_x M`.
* $`\operatorname{fixedPointDet}(I, f, x)`: the determinant $`\det (1 - df_x)`, with $`df_x` read in
  the charts at $`x` and $`f(x)`.
* $`\operatorname{fixedPointSign}(I, f, x)`: over $`\mathbb{R}`, $`1` when
  {forward}`TauCeti.fixedPointDet` of $`I`, $`f` and $`x` is positive and $`-1` otherwise.

## Main results

* {forward}`TauCeti.isNondegenerateFixedPt_iff_not_hasEigenvalue_one`: the eigenvalue test at a
  differentiable fixed point, without a finite-dimensionality assumption.
* {forward}`Diffeomorph.isNondegenerateFixedPt_iff_of_semiconj`: nondegeneracy is invariant under
  conjugation by a diffeomorphism.
* {forward}`PartialDiffeomorph.isNondegenerateFixedPt_of_eventuallyEq_symm_comp`: nondegeneracy of a
  map read through a partial diffeomorphism.
* {forward}`TauCeti.IsNondegenerateFixedPt.eventually_not_isFixedPt`: on a manifold modelled on a
  finite-dimensional space over a complete field, nondegenerate fixed points are isolated.
* {forward}`TauCeti.IsNondegenerateFixedPt.exists_pos_forall_mem_closedBall_isFixedPt_eq`: on a
  metric manifold, some closed ball around a nondegenerate fixed point contains no other fixed
  point.
* {forward}`IsCompact.finite_of_isNondegenerateFixedPt`: on a manifold modelled on a
  finite-dimensional space over a complete field, a compact set of nondegenerate fixed points is
  finite.
* {forward}`TauCeti.finite_fixedPoints_of_isNondegenerateFixedPt`: on a compact manifold modelled on
  a finite-dimensional space over a complete field, a continuous map whose fixed points are all
  nondegenerate has finitely many fixed points.
* {forward}`TauCeti.isNondegenerateFixedPt_iterate_iff`: at a fixed point with differential $`D`,
  the point is a nondegenerate fixed point of $`f^n` exactly when $`D^n` fixes no nonzero vector.
* {forward}`TauCeti.IsNondegenerateFixedPt.eq_zero_of_pow_apply_eq_smul`: at a nondegenerate fixed
  point of {forward_lean}`f^[m * j]`, no $`\varepsilon` with $`\varepsilon^j = 1` is an eigenvalue
  of $`D^m`.
* {forward}`TauCeti.IsNondegenerateUpToPeriod.finite_ptsOfPeriod`,
  {forward}`TauCeti.IsNondegenerateUpToPeriod.finite_setOf_isPeriodicPt`: finitely many periodic
  points of period at most $`N` on a compact manifold.
* {forward}`TauCeti.finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod`: a map nondegenerate up
  to every period has finitely many fixed points of each positive iterate.
* {forward}`TauCeti.IsNondegenerateUpToPeriod.eq_zero_of_pow_apply_eq_smul`,
  {forward}`TauCeti.IsNondegenerateUpToPeriod.det_smul_one_sub_pow_ne_zero`: nondegeneracy up to
  period $`N` excludes every $`\varepsilon` with $`\varepsilon^j = 1` as an eigenvalue of the return
  map of the $`m`-fold cover of an orbit of period $`k` when $`k \cdot m \cdot j \le N`. For
  $`j = 2`, nondegeneracy up to period $`2 \cdot N` excludes the eigenvalues $`\pm1` of the return
  maps of all covers of period at most $`N`.
* {forward}`TauCeti.fixedPointDerivative_iterate`: at a fixed point where $`f` is differentiable,
  the fixed-point derivative of $`f^n` is the $`n`-th power of that of $`f`.
* {forward}`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`: for a periodic point $`x` of
  period $`n` of a map differentiable along its orbit, $`\det (1 - d(f^n))` is the same at every
  point $`f^j x` of the orbit.
* {forward}`HasFDerivAt.isNondegenerateFixedPt_iff_injective_id_sub`: on a normed space, a fixed
  point at which $`f` has derivative $`D` is nondegenerate exactly when $`1 - D` is injective.
* {forward}`HasFDerivAt.isNondegenerateFixedPt_iff_isInvertible_id_sub`: in finite dimensions,
  exactly when $`1 - D` is invertible.
* {forward}`TauCeti.IsNondegenerateFixedPt.isInvertible_id_sub_fderiv`: so $`1 - Df(x)` is
  invertible at a nondegenerate fixed point of a map of a finite-dimensional normed space.
* {forward}`TauCeti.IsNondegenerateFixedPt.det_one_sub_fderiv_ne_zero`: on a finite-dimensional
  normed space, $`\det (1 - df_x) \ne 0` at a nondegenerate fixed point $`x`.
* {forward}`TauCeti.isNondegenerateFixedPt_iff_det_id_sub_ne_zero`: in finite dimensions, a fixed
  point at which $`f` is differentiable is nondegenerate exactly when $`\det (1 - df_x) \ne 0`.
* {forward}`PartialDiffeomorph.isNondegenerateFixedPt_iff_det_id_sub_fderiv_ne_zero`: the same
  criterion read in a partial diffeomorphism $`c` to the model space, with $`df_x` replaced by the
  derivative of $`c \circ f \circ c^{-1}` at $`c(x)`.
* {forward}`TauCeti.IsNondegenerateUpToPeriod.det_id_sub_fixedPointDerivative_iterate_ne_zero`: so a
  map nondegenerate up to period $`N` has $`\det (1 - d(f^k)_x) \ne 0` at every periodic point $`x`
  of positive period $`k \le N`.
* {forward}`TauCeti.isNondegenerateFixedPt_iterate_apply_iterate_iff`: in finite dimensions, the
  points of a periodic orbit of period $`n` are all nondegenerate fixed points of $`f^n` or none is.
* {forward}`TauCeti.det_id_sub_fderivWithin_extChartAt_comp_extChartAt_symm`: $`\det (1 - df_x)` at
  a fixed point can be computed in any chart.
* {forward}`TauCeti.isNondegenerateFixedPt_iff_injective_sub_id_of_hasFDerivWithinAt`: so can
  nondegeneracy, as injectivity of $`B - 1` for the derivative $`B` of the coordinate expression.
* {forward}`TauCeti.fixedPointDet_eq_det_id_sub_fixedPointDerivative`,
  {forward}`TauCeti.fixedPointDet_eq_det_id_sub_fderivWithin_extChartAt`: at a fixed point,
  {forward (full := TauCeti.fixedPointDet)}`fixedPointDet` is $`\det (1 - df_x)` for the fixed-point
  derivative, and, when $`f` is continuous at $`x` on a $`C^1` manifold, can be computed in any
  chart.
* {forward}`TauCeti.fixedPointDet_ne_zero_iff`: in finite dimensions, a fixed point at which $`f` is
  differentiable is nondegenerate exactly when {forward}`TauCeti.fixedPointDet` of $`I`, $`f` and
  $`x` is nonzero.
* {forward}`Diffeomorph.fixedPointDet_eq_of_semiconj`,
  {forward}`Diffeomorph.fixedPointSign_eq_of_semiconj`: invariance under conjugation by a
  diffeomorphism.
* {forward}`TauCeti.fixedPointDet_iterate`: {forward}`TauCeti.fixedPointDet` of $`I`, $`f^n` and
  $`x` equals $`\det (1 - D^n)` at a fixed point where $`f` is differentiable.
* {forward}`TauCeti.fixedPointSign_eq_sign`: where {forward}`TauCeti.fixedPointDet` of $`I`, $`f`
  and $`x` is nonzero, the Lefschetz sign is its sign.
* {forward}`TauCeti.fixedPointSign_iterate_apply_iterate`: the Lefschetz sign of $`f^n` is constant
  along a periodic orbit of period $`n`.
* {forward}`TauCeti.fixedPointSign_iterate_succ`: at a fixed point $`x` where $`f` is
  differentiable, the Lefschetz signs of the iterates {forward_lean}`f^[k + 1]` at which $`x` is
  nondegenerate form a geometric sequence.
* {forward}`TauCeti.fixedPointSign_iterate`,
  {forward}`TauCeti.IsNondegenerateFixedPt.fixedPointSign_eq`: on a finite-dimensional real model,
  at a fixed point where $`f` is differentiable with fixed-point derivative $`D`, the Lefschetz sign
  of $`f^k` is $`(-1)^i_+ \cdot (-1)^{(k + 1) \cdot i_-}` when
  $`\operatorname{fixedPointDet}(I, f^k, x) \ne 0`, and that of a nondegenerate fixed point is
  $`(-1)^i_+`, for the numbers $`i_+` and $`i_-` of real eigenvalues of $`D` in $`(1, \infty)` and
  $`(-\infty, -1)`.

## References

* V. Guillemin, A. Pollack, _Differential Topology_, Prentice-Hall, 1974, Chapter 3, §4
  (Lefschetz fixed points: nondegeneracy, isolation and finiteness on compact manifolds, and the
  local Lefschetz number, the sign of the determinant of $`df_x - I`).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 11.1 (nondegenerate fixed points of Hamiltonian symplectomorphisms).
* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  209–244, §1.1 (the sign $`\operatorname{sgn} \det (1 - df_x)` of a nondegenerate fixed point).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {f : M → M} {x : M}

variable (I) in
/-- A *nondegenerate fixed point* of $`f : M \to M` is a fixed point {lean}`x` at which {lean}`f` is
differentiable and $`1` is not an eigenvalue of the differential: $`df_x v = v` only for $`v = 0`.
In finite dimensions this says that $`df_x - 1` is invertible. -/
def IsNondegenerateFixedPt (f : M → M) (x : M) : Prop :=
  IsFixedPt f x ∧ MDifferentiableAt I I f x ∧ ∀ v : TangentSpace I x, mfderiv I I f x v = v → v = 0

/-- The defining characterization of a nondegenerate fixed point. -/
theorem isNondegenerateFixedPt_iff :
    IsNondegenerateFixedPt I f x ↔
      IsFixedPt f x ∧ MDifferentiableAt I I f x ∧
        ∀ v : TangentSpace I x, mfderiv I I f x v = v → v = 0 :=
  Iff.rfl

/-- A differentiable fixed point is nondegenerate exactly when the differential has no eigenvalue
$`1`. The two tangent spaces at {lean}`x` and {lean}`f x` are both modelled on {lean}`E`, so the
differential can be read as an endomorphism of the tangent space at {lean}`x`. -/
theorem isNondegenerateFixedPt_iff_not_hasEigenvalue_one (hx : IsFixedPt f x)
    (hf : MDifferentiableAt I I f x) :
    IsNondegenerateFixedPt I f x ↔
      ¬Module.End.HasEigenvalue (mfderiv I I f x).toLinearMap 1 := by
  simp only [isNondegenerateFixedPt_iff, hx, hf, true_and]
  -- The differential targets the tangent space at `f x`. Both tangent spaces unfold to `E`,
  -- but the eigenspace simp lemmas need an endomorphism with matching base points.
  let D : TangentSpace I x →L[𝕜] TangentSpace I x := mfderiv I I f x
  change (∀ v, D v = v → v = 0) ↔ ¬Module.End.HasEigenvalue D.toLinearMap 1
  simp only [Module.End.hasEigenvalue_iff, not_ne_iff, Submodule.eq_bot_iff,
    Module.End.mem_eigenspace_iff, one_smul, ContinuousLinearMap.coe_coe]

namespace IsNondegenerateFixedPt

/-- A nondegenerate fixed point is a fixed point. -/
theorem isFixedPt (h : IsNondegenerateFixedPt I f x) : IsFixedPt f x :=
  h.1

/-- A map is differentiable at each of its nondegenerate fixed points. -/
theorem mdifferentiableAt (h : IsNondegenerateFixedPt I f x) : MDifferentiableAt I I f x :=
  h.2.1

/-- At a nondegenerate fixed point, the only tangent vector fixed by the differential is zero. -/
theorem eq_zero_of_mfderiv_apply_eq (h : IsNondegenerateFixedPt I f x) {v : TangentSpace I x}
    (hv : mfderiv I I f x v = v) : v = 0 :=
  h.2.2 v hv

/-- Being a nondegenerate fixed point only depends on the germ of the map at the point. -/
theorem congr_of_eventuallyEq {g : M → M} (h : IsNondegenerateFixedPt I f x) (hfg : g =ᶠ[𝓝 x] f) :
    IsNondegenerateFixedPt I g x :=
  ⟨hfg.eq_of_nhds.trans h.isFixedPt, h.mdifferentiableAt.congr_of_eventuallyEq hfg,
    fun v hv ↦ h.eq_zero_of_mfderiv_apply_eq <| by
      -- `tangentSpaceCast` between the tangent spaces at `g x` and `f x` is the identity of `E`.
      rw [hfg.mfderiv_eq] at hv
      exact hv⟩

end IsNondegenerateFixedPt

/-- *Nondegeneracy is invariant under conjugation by a diffeomorphism.* If a diffeomorphism
{lean}`Φ` intertwines {lean}`f` and {lean}`g`, $`\Phi \circ f = g \circ \Phi`, then {lean}`Φ x` is a
nondegenerate fixed point of {lean}`g` exactly when {lean}`x` is a nondegenerate fixed point of
{lean}`f`: the differential of {lean}`Φ` at {lean}`x` carries the vectors fixed by $`df_x`
bijectively to those fixed by $`dg_{\Phi x}`. -/
theorem _root_.Diffeomorph.isNondegenerateFixedPt_iff_of_semiconj {F H' N : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {g : N → N}
    (h : Semiconj Φ f g) :
    IsNondegenerateFixedPt J g (Φ x) ↔ IsNondegenerateFixedPt I f x := by
  have hcomp : (Φ : M → N) ∘ f = g ∘ Φ := funext h
  have hfix : IsFixedPt g (Φ x) ↔ IsFixedPt f x := by
    rw [IsFixedPt, IsFixedPt, ← h x]
    exact Φ.injective.eq_iff
  have hdiff : MDifferentiableAt J J g (Φ x) ↔ MDifferentiableAt I I f x := by
    rw [← (Φ.isLocalDiffeomorph x).mdifferentiableAt_comp_iff hn, ← hcomp,
      Φ.mdifferentiableAt_diffeomorph_comp_iff hn]
  have hl (w : E) : (mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x w) : E) = w :=
    Φ.mfderiv_symm_apply_mfderiv_apply hn x w
  have hr (v : F) : (mfderiv I J Φ x (mfderiv J I Φ.symm (Φ x) v) : F) = v :=
    Φ.mfderiv_apply_mfderiv_symm_apply hn x v
  have hinj : Injective (mfderiv I J Φ x : E → F) := fun a b hab ↦ by rw [← hl a, hab, hl b]
  -- At a fixed point of `f`, `dg (dΦ w) = dΦ (df w)` for every `w`.
  have hfg (hfx : f x = x) (w : E) :
      (mfderiv J J g (Φ x) (mfderiv I J Φ x w) : F) = mfderiv I J Φ x (mfderiv I I f x w) := by
    have hΦ : (mfderiv I J Φ (f x) : E →L[𝕜] F) = mfderiv I J Φ x := by rw [hfx]
    exact (Φ.mfderiv_apply_mfderiv_of_comp_eventuallyEq hn (.of_forall h) w).trans
      (congrArg (fun L : E →L[𝕜] F ↦ L (mfderiv I I f x w)) hΦ)
  constructor
  · rintro ⟨hgx, hgd, hg⟩
    have hfx : f x = x := (hfix.1 hgx).eq
    refine ⟨hfix.1 hgx, hdiff.1 hgd, fun w hw ↦ ?_⟩
    have hw' : (mfderiv I I f x w : E) = w := hw
    exact hinj ((hg _ ((hfg hfx w).trans (congrArg _ hw'))).trans (map_zero _).symm)
  · rintro ⟨hfx, hfd, hf⟩
    refine ⟨hfix.2 hfx, hdiff.2 hfd, fun v hv ↦ ?_⟩
    -- Every tangent vector at `Φ x` is `dΦ w` for a tangent vector `w` at `x`.
    obtain ⟨w, rfl⟩ : ∃ w : E, (mfderiv I J Φ x w : F) = v := ⟨_, hr v⟩
    have hw : (mfderiv I I f x w : E) = w := hinj ((hfg hfx w).symm.trans hv)
    exact (congrArg (mfderiv I J Φ x) (hf w hw)).trans (map_zero _)

/-- *Nondegeneracy read in a partial diffeomorphism.* Let {lean}`κ` be a partial diffeomorphism of
nonzero regularity from {lean}`M` to {lean}`N`, and {lean}`x` a point of its source. If {lean}`g`
agrees near {lean}`x` with $`\kappa^{-1} \circ G \circ \kappa`, and {lean}`κ x` is a nondegenerate
fixed point of {lean}`G`, then {lean}`x` is a nondegenerate fixed point of {lean}`g`: the
differential of {lean}`κ` at {lean}`x` carries the vectors fixed by $`dg_x` to vectors fixed by
$`dG_{\kappa(x)}`. This is the local form of
{name}`Diffeomorph.isNondegenerateFixedPt_iff_of_semiconj`, for maps known only through a chart. -/
theorem _root_.PartialDiffeomorph.isNondegenerateFixedPt_of_eventuallyEq_symm_comp
    {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {J : ModelWithCorners 𝕜 F H'} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}
    (κ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) {g : M → M} {G : N → N} (hx : x ∈ κ.source)
    (hgG : g =ᶠ[𝓝 x] κ.symm ∘ G ∘ κ) (hG : IsNondegenerateFixedPt J G (κ x)) :
    IsNondegenerateFixedPt I g x := by
  have hGx : G (κ x) = κ x := hG.isFixedPt
  have hκx : κ x ∈ κ.target := κ.map_source hx
  have hs : HasMFDerivAt J I κ.symm (G (κ x)) (mfderiv J I κ.symm (κ x)) := by
    rw [hGx]
    exact (κ.symm.mdifferentiableAt hn hκx).hasMFDerivAt
  have hD : HasMFDerivAt I I (κ.symm ∘ G ∘ κ) x
      ((mfderiv J I κ.symm (κ x)).comp ((mfderiv J J G (κ x)).comp (mfderiv I J κ x))) :=
    hs.comp x (hG.mdifferentiableAt.hasMFDerivAt.comp x (κ.mdifferentiableAt hn hx).hasMFDerivAt)
  have hfix : IsFixedPt (κ.symm ∘ G ∘ κ) x := by
    rw [IsFixedPt, comp_apply, comp_apply, hGx]
    exact κ.left_inv hx
  -- The differential of `κ⁻¹` at `κ x` is injective, with left inverse the differential of `κ`.
  have hinj : Injective (mfderiv J I κ.symm (κ x)) := fun a b hab ↦ by
    rw [← κ.mfderiv_apply_mfderiv_symm_apply hn hκx a, hab,
      κ.mfderiv_apply_mfderiv_symm_apply hn hκx b]
  refine IsNondegenerateFixedPt.congr_of_eventuallyEq ⟨hfix, hD.mdifferentiableAt, fun v hv ↦ ?_⟩
    hgG
  rw [hD.mfderiv] at hv
  -- `dκ v` is fixed by `dG`, so it vanishes, and so does `v = dκ⁻¹ (dκ v)`. The composite in `hv`
  -- is applied to `v` without unfolding: `ContinuousLinearMap.comp_apply` does not match through
  -- the tangent-space synonyms, but the two forms agree by definition.
  have hw : mfderiv J J G (κ x) (mfderiv I J κ x v) = mfderiv I J κ x v :=
    hinj (hv.trans (κ.mfderiv_symm_apply_mfderiv_apply hn hx v).symm)
  rw [← κ.mfderiv_symm_apply_mfderiv_apply hn hx v, hG.eq_zero_of_mfderiv_apply_eq hw]
  exact map_zero _

namespace IsNondegenerateFixedPt

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

/-- *Nondegenerate fixed points are isolated.* On a manifold modelled on a finite-dimensional space
over a complete field, if {lean}`x` is a nondegenerate fixed point of {lean}`f`, then no point
$`y \ne x` close to {lean}`x` is fixed by {lean}`f`. The manifold may have boundary or corners. -/
theorem eventually_not_isFixedPt (h : IsNondegenerateFixedPt I f x) :
    ∀ᶠ y in 𝓝[≠] x, ¬IsFixedPt f y := by
  have hf := h.mdifferentiableAt
  set φ := extChartAt I x
  have hfx : f x = x := h.isFixedPt
  have hφ : extChartAt I (f x) = φ := by rw [hfx]
  -- In the chart at `x`, the coordinate expression `g` of `f` has derivative `D = df_x` within
  -- `range I`, so `z ↦ g z - z` has derivative `D - 1`, which is injective.
  set D : E →L[𝕜] E := mfderiv I I f x
  have hg : HasFDerivWithinAt (fun z ↦ φ (f (φ.symm z)) - z) (D - ContinuousLinearMap.id 𝕜 E)
      (range I) (φ x) := by
    have h2 := hf.hasMFDerivAt.2
    simp only [writtenInExtChartAt, hφ] at h2
    exact h2.sub (hasFDerivWithinAt_id _ _)
  have hinj : Injective (D - ContinuousLinearMap.id 𝕜 E) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact h.eq_zero_of_mfderiv_apply_eq (sub_eq_zero.1 hv)
  obtain ⟨K, -, hK⟩ :=
    (D - ContinuousLinearMap.id 𝕜 E).toLinearMap.injective_iff_antilipschitz.1 hinj
  have hne := hg.eventually_ne (c := 0) ⟨K, hK⟩
  -- The chart sends points `y ≠ x` near `x` to points `≠ φ x` of `range I`.
  have hsource : (extChartAt I x).source ∈ 𝓝[≠] x :=
    mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds x)
  have htends : Tendsto φ (𝓝[≠] x) (𝓝[range I \ {φ x}] (φ x)) :=
    tendsto_extChartAt_nhdsWithin_range_sdiff_singleton x
  have hfsource : f ⁻¹' (extChartAt I x).source ∈ 𝓝[≠] x :=
    mem_nhdsWithin_of_mem_nhds (hf.continuousAt.preimage_mem_nhds
      (by rw [hfx]; exact extChartAt_source_mem_nhds x))
  filter_upwards [htends.eventually hne, hsource, hfsource] with y hy hys _ hfix
  apply hy
  rw [(extChartAt I x).left_inv hys, hfix.eq, sub_self]

/-- *A closed ball isolating a nondegenerate fixed point.* On a metric manifold modelled on a
finite-dimensional space over a complete field, a nondegenerate fixed point {lean}`x` of {lean}`g`
is the only fixed point of {lean}`g` in some closed ball of positive radius around {lean}`x`. -/
theorem exists_pos_forall_mem_closedBall_isFixedPt_eq {X : Type*} [PseudoMetricSpace X]
    [ChartedSpace H X] {g : X → X} {x : X} (h : IsNondegenerateFixedPt I g x) :
    ∃ r > 0, ∀ y ∈ Metric.closedBall x r, IsFixedPt g y → y = x := by
  obtain ⟨r, hr, hr'⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_closedBall _).eventually_iff.1
    h.eventually_not_isFixedPt
  exact ⟨r, hr, fun y hy hyfix ↦ by_contra fun hyx ↦ hr' ⟨hy, hyx⟩ hyfix⟩

end IsNondegenerateFixedPt

/-- *Finiteness of compact sets of nondegenerate fixed points.* On a manifold modelled on a
finite-dimensional space, a compact set all of whose points are nondegenerate fixed points of
{lean}`f` is finite, since each of its points is isolated among the fixed points of {lean}`f`. -/
theorem _root_.IsCompact.finite_of_isNondegenerateFixedPt [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] {s : Set M} (hs : IsCompact s)
    (h : ∀ x ∈ s, IsNondegenerateFixedPt I f x) : s.Finite :=
  hs.finite <| isDiscrete_iff_nhdsNE.2 fun x hx ↦ inf_principal_eq_bot.2 <|
    (h x hx).eventually_not_isFixedPt.mono fun y hy hys ↦ hy (h y hys).isFixedPt

/-- *Finiteness of nondegenerate fixed points.* A continuous self-map of a compact manifold,
modelled on a finite-dimensional space, all of whose fixed points are nondegenerate has only
finitely many fixed points. -/
theorem finite_fixedPoints_of_isNondegenerateFixedPt [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    [CompactSpace M] [T2Space M] (hf : Continuous f)
    (h : ∀ x ∈ fixedPoints f, IsNondegenerateFixedPt I f x) : (fixedPoints f).Finite :=
  (isClosed_fixedPoints hf).isCompact.finite_of_isNondegenerateFixedPt h

/-! ### Iterates

At a fixed point $`x` of $`f` the chain rule makes the differential of the iterate $`f^n` the
$`n`-th power of $`df_x` ({name}`HasMFDerivAt.iterate`). For a periodic point of period $`k`,
applied to $`f^k`, this says that the return map of the $`m`-fold cover of the periodic orbit is the
$`m`-th power of the return map of the orbit. -/

/-- At a fixed point {lean}`x` of {lean}`f` with differential {lean}`D`, the point {lean}`x` is a
nondegenerate fixed point of $`f^n` exactly when $`D^n` fixes no nonzero tangent vector. -/
theorem isNondegenerateFixedPt_iterate_iff {D : TangentSpace I x →L[𝕜] TangentSpace I x}
    (hD : HasMFDerivAt I I f x D) (hx : IsFixedPt f x) {n : ℕ} :
    IsNondegenerateFixedPt I f^[n] x ↔ ∀ v : TangentSpace I x, (D ^ n) v = v → v = 0 := by
  have hDn := hD.iterate hx.eq n
  rw [isNondegenerateFixedPt_iff, hDn.mfderiv]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx.iterate n, hDn.mdifferentiableAt, h⟩⟩

namespace IsNondegenerateFixedPt

/-- *Roots of unity are not eigenvalues at a nondegenerate fixed point of an iterate.* Let {lean}`f`
fix {lean}`x` with differential {lean}`D`. If {lean}`x` is a nondegenerate fixed point of
{lean}`f^[m * j]` and $`\varepsilon^j = 1`, then $`(D^m) v = \varepsilon \cdot v` only for $`v = 0`.
For $`j = 2` this excludes both eigenvalues $`1` and $`-1` of $`D^m`. -/
theorem eq_zero_of_pow_apply_eq_smul {D : TangentSpace I x →L[𝕜] TangentSpace I x}
    (hD : HasMFDerivAt I I f x D) (hx : IsFixedPt f x) {m j : ℕ}
    (h : IsNondegenerateFixedPt I f^[m * j] x) {ε : 𝕜} (hε : ε ^ j = 1) {v : TangentSpace I x}
    (hv : (D ^ m) v = ε • v) : v = 0 := by
  refine (isNondegenerateFixedPt_iterate_iff hD hx).1 h v ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · exact map_zero _
  have hev : Module.End.HasEigenvector (↑(D ^ m) : TangentSpace I x →ₗ[𝕜] TangentSpace I x) ε v :=
    ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩
  have hj := hev.pow_apply j
  rw [← ContinuousLinearMap.toLinearMap_pow, hε, one_smul] at hj
  rwa [pow_mul]

/-- A fixed point of {lean}`f` at which {lean}`f` is differentiable is nondegenerate as soon as it
is a nondegenerate fixed point of some iterate $`f^n`. -/
theorem of_iterate (hf : MDifferentiableAt I I f x) (hx : IsFixedPt f x) {n : ℕ}
    (h : IsNondegenerateFixedPt I f^[n] x) : IsNondegenerateFixedPt I f x := by
  -- Name the differential with the endomorphism type that `HasMFDerivAt.iterate` expects.
  let D : TangentSpace I x →L[𝕜] TangentSpace I x := mfderiv I I f x
  have hD : HasMFDerivAt I I f x D := hf.hasMFDerivAt
  rw [← one_mul n] at h
  refine ⟨hx, hf, fun v hv ↦ h.eq_zero_of_pow_apply_eq_smul hD hx (one_pow n) ?_⟩
  rwa [pow_one, one_smul]

end IsNondegenerateFixedPt

/-! ### Nondegeneracy up to a period

A map is nondegenerate up to period $`N` when every periodic orbit of period at most $`N` is
nondegenerate. On a compact manifold such a map has finitely many periodic points of each of these
periods. Since the return map of the $`m`-fold cover of an orbit of period $`k` is the $`m`-th power
of the return map of the orbit, nondegeneracy up to period $`2 \cdot N` also excludes the eigenvalue
$`-1` from the return maps of all covers of period at most $`N`. In the count of pseudoholomorphic
tori in a symplectic suspension, these two eigenvalues govern the normal operators twisted by the
trivial and by the nontrivial sign character along the orbit. -/

variable (I) in
/-- A map $`f : M \to M` is *nondegenerate up to period {lean}`N`* when every periodic point of
{lean}`f` with a positive period $`k \le N` is a nondegenerate fixed point of $`f^k`: the return map
of no periodic orbit of period at most {lean}`N` has the eigenvalue $`1`. A map that is
nondegenerate up to every period is called strongly nondegenerate. -/
def IsNondegenerateUpToPeriod (f : M → M) (N : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄, 0 < k → k ≤ N → ∀ ⦃x : M⦄, IsPeriodicPt f k x → IsNondegenerateFixedPt I f^[k] x

/-- The defining characterization of nondegeneracy up to a period. -/
theorem isNondegenerateUpToPeriod_iff {N : ℕ} :
    IsNondegenerateUpToPeriod I f N ↔
      ∀ ⦃k : ℕ⦄, 0 < k → k ≤ N → ∀ ⦃x : M⦄, IsPeriodicPt f k x →
        IsNondegenerateFixedPt I f^[k] x :=
  Iff.rfl

/-- Every map is nondegenerate up to period $`0`. -/
@[simp]
theorem isNondegenerateUpToPeriod_zero : IsNondegenerateUpToPeriod I f 0 :=
  fun _ hk hk0 ↦ absurd hk (by omega)

namespace IsNondegenerateUpToPeriod

variable {N : ℕ}

/-- Nondegeneracy up to period {lean}`N` implies nondegeneracy up to every smaller period. -/
theorem mono (h : IsNondegenerateUpToPeriod I f N) {N' : ℕ} (hN : N' ≤ N) :
    IsNondegenerateUpToPeriod I f N' :=
  fun _ hk hkN _ hx ↦ h hk (hkN.trans hN) hx

/-- A periodic point of positive period $`k \le N` of a map nondegenerate up to period {lean}`N` is
a nondegenerate fixed point of $`f^k`. -/
theorem isNondegenerateFixedPt (h : IsNondegenerateUpToPeriod I f N) {k : ℕ} (hk : 0 < k)
    (hkN : k ≤ N) (hx : IsPeriodicPt f k x) : IsNondegenerateFixedPt I f^[k] x :=
  h hk hkN hx

/-- *Covers of nondegenerate orbits and roots of unity.* Let {lean}`f` be nondegenerate up to period
{lean}`N`, let {lean}`x` be a periodic point of period $`k > 0`, and let {lean}`D` be the
differential of $`f^k` at {lean}`x`, the return map of its orbit. If $`k \cdot m \cdot j \le N` with
$`m, j > 0` and $`\varepsilon^j = 1`, then $`(D^m) v = \varepsilon \cdot v` forces $`v = 0`: the
return map $`D^m` of the {lean}`m`-fold cover does not have the eigenvalue {lean}`ε`. For $`j = 2`,
nondegeneracy up to period $`2 \cdot N` excludes both eigenvalues $`1` and $`-1` of the return maps
of all covers of period $`k \cdot m \le N`. -/
theorem eq_zero_of_pow_apply_eq_smul (h : IsNondegenerateUpToPeriod I f N) {k m j : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hj : 0 < j) (hkmj : k * m * j ≤ N) (hx : IsPeriodicPt f k x)
    {D : TangentSpace I x →L[𝕜] TangentSpace I x} (hD : HasMFDerivAt I I f^[k] x D) {ε : 𝕜}
    (hε : ε ^ j = 1) {v : TangentSpace I x} (hv : (D ^ m) v = ε • v) : v = 0 := by
  have hnd := h (by positivity) (by rwa [← mul_assoc]) (hx.mul_const (m * j))
  rw [iterate_mul] at hnd
  exact hnd.eq_zero_of_pow_apply_eq_smul hD hx.isFixedPt hε hv

/-- *Covers of nondegenerate orbits.* Let {lean}`f` be nondegenerate up to period {lean}`N`, let
{lean}`x` be a periodic point of period $`k > 0`, and let {lean}`D` be the differential of $`f^k` at
{lean}`x`, the return map of its orbit. If $`k \cdot m \le N` with $`m > 0`, then the return map
$`D^m` of the {lean}`m`-fold cover fixes no nonzero tangent vector. -/
theorem eq_zero_of_pow_apply_eq (h : IsNondegenerateUpToPeriod I f N) {k m : ℕ} (hk : 0 < k)
    (hm : 0 < m) (hkm : k * m ≤ N) (hx : IsPeriodicPt f k x)
    {D : TangentSpace I x →L[𝕜] TangentSpace I x} (hD : HasMFDerivAt I I f^[k] x D)
    {v : TangentSpace I x} (hv : (D ^ m) v = v) : v = 0 :=
  h.eq_zero_of_pow_apply_eq_smul hk hm one_pos (by rwa [mul_one]) hx hD (one_pow 1)
    (by rwa [one_smul])

/-- *Determinant form of {name}`TauCeti.IsNondegenerateUpToPeriod.eq_zero_of_pow_apply_eq_smul`.* If
{lean}`f` is nondegenerate up to period {lean}`N`, {lean}`x` has period $`k > 0` and {lean}`D` is
the differential of $`f^k` at {lean}`x`, then $`\det (\varepsilon - D^m) \ne 0` for
$`\varepsilon^j = 1`, $`m, j > 0` and $`k \cdot m \cdot j \le N`. For $`j = 2`, nondegeneracy up to
period $`2 \cdot N` gives $`\det (\pm1 - D^m) \ne 0` for all covers of period $`k \cdot m \le N`. In
infinite dimension {name}`LinearMap.det` is $`1`, so the statement holds by convention. -/
theorem det_smul_one_sub_pow_ne_zero
    (h : IsNondegenerateUpToPeriod I f N) {k m j : ℕ} (hk : 0 < k) (hm : 0 < m) (hj : 0 < j)
    (hkmj : k * m * j ≤ N) (hx : IsPeriodicPt f k x)
    {D : TangentSpace I x →L[𝕜] TangentSpace I x} (hD : HasMFDerivAt I I f^[k] x D) {ε : 𝕜}
    (hε : ε ^ j = 1) :
    LinearMap.det
      ((ε • 1 - D ^ m : TangentSpace I x →L[𝕜] TangentSpace I x) :
        TangentSpace I x →ₗ[𝕜] TangentSpace I x) ≠ 0 := by
  by_cases hfin : Module.Finite 𝕜 (TangentSpace I x)
  swap
  · rw [LinearMap.det_eq_one_of_not_module_finite hfin]
    exact one_ne_zero
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, eq_bot_iff]
  intro v hv
  refine (Submodule.mem_bot 𝕜).2 (h.eq_zero_of_pow_apply_eq_smul hk hm hj hkmj hx hD hε ?_)
  simpa [sub_eq_zero, eq_comm (b := ε • v), ← ContinuousLinearMap.toLinearMap_pow] using hv

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [CompactSpace M] [T2Space M]

/-- *Finiteness of nondegenerate periodic points.* On a compact manifold modelled on a
finite-dimensional space over a complete field, a continuous map nondegenerate up to period
{lean}`N` has only finitely many periodic points of each positive period $`k \le N`. -/
theorem finite_ptsOfPeriod (h : IsNondegenerateUpToPeriod I f N) (hf : Continuous f) {k : ℕ}
    (hk : 0 < k) (hkN : k ≤ N) : (ptsOfPeriod f k).Finite :=
  -- `ptsOfPeriod f k` is by definition the fixed-point set of `f^[k]`.
  finite_fixedPoints_of_isNondegenerateFixedPt (hf.iterate k) fun _ hx ↦ h hk hkN hx

/-- On a compact manifold modelled on a finite-dimensional space over a complete field, a
continuous map nondegenerate up to period {lean}`N` has only finitely many points of some positive
period at most {lean}`N`. -/
theorem finite_setOf_isPeriodicPt (h : IsNondegenerateUpToPeriod I f N) (hf : Continuous f) :
    {x | ∃ k, 0 < k ∧ k ≤ N ∧ IsPeriodicPt f k x}.Finite := by
  refine ((Set.finite_Icc 1 N).biUnion fun k hk ↦ h.finite_ptsOfPeriod hf hk.1 hk.2).subset ?_
  rintro x ⟨k, hk, hkN, hx⟩
  exact Set.mem_biUnion ⟨hk, hkN⟩ hx

end IsNondegenerateUpToPeriod

/-- On a compact manifold modelled on a finite-dimensional space over a complete field, a
continuous map nondegenerate up to every period has only finitely many fixed points of each
positive iterate. -/
theorem finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] [CompactSpace M] [T2Space M]
    (h : ∀ N, IsNondegenerateUpToPeriod I f N) (hf : Continuous f) :
    ∀ n, 0 < n → (ptsOfPeriod f n).Finite :=
  fun n hn ↦ (h n).finite_ptsOfPeriod hf hn le_rfl

/-! ### The fixed-point derivative

At a fixed point $`x` of $`f` the differential $`df_x : T_x M \to T_{f x} M` becomes an endomorphism
of $`T_x M` once its target is transported along $`f(x) = x`. In a chart at another point $`x'`, the
derivative of the coordinate expression of $`f` at the fixed point is this endomorphism conjugated
by the derivative of the transition map, so $`\det (1 - df_x)`, and over $`\mathbb{R}` its sign, is
intrinsic. -/

variable (I) in
/-- The *fixed-point derivative* of $`f : M \to M` at a fixed point {lean}`x`: the differential
$`df_x : T_x M \to T_{f x} M`, viewed as an endomorphism of $`T_x M` by transporting its target
along {lean}`f x = x`. Over $`\mathbb{R}`, at a nondegenerate fixed point in the interior of the
manifold, the sign of $`\det (1 - df_x)` is the contribution of {lean}`x` to the Lefschetz
fixed-point formula. -/
noncomputable def fixedPointDerivative (f : M → M) (x : {x // f x = x}) :
    TangentSpace I x.val →ₗ[𝕜] TangentSpace I x.val :=
  (x.property ▸ mfderiv I I f x.val).toLinearMap

/-- The fixed-point derivative of {lean}`f` at {lean}`x` acts as the differential $`df_x`. -/
@[simp]
theorem fixedPointDerivative_apply (x : {x // f x = x}) (v : TangentSpace I x.val) :
    fixedPointDerivative I f x v = mfderiv I I f x.val v := by
  obtain ⟨x, hx⟩ := x
  -- Transport along any equation `y = x` acts trivially on the underlying tangent vectors.
  have key : ∀ {y : M} (h : y = x) (L : TangentSpace I x →L[𝕜] TangentSpace I y)
      (v : TangentSpace I x), (h ▸ L) v = L v := by
    rintro y rfl L v
    rfl
  exact key hx _ v

/-- If {lean}`f` has differential {lean}`D` at a fixed point {lean}`x`, then its fixed-point
derivative at {lean}`x` is {lean}`D`. -/
theorem _root_.HasMFDerivAt.fixedPointDerivative_eq {x : {x // f x = x}}
    {D : TangentSpace I x.val →L[𝕜] TangentSpace I x.val} (hD : HasMFDerivAt I I f x.val D) :
    fixedPointDerivative I f x = D :=
  LinearMap.ext fun v ↦ by rw [fixedPointDerivative_apply, hD.mfderiv]; rfl

/-- On a normed space, with its trivial chart, the fixed-point derivative acts as the Fréchet
derivative. -/
theorem fixedPointDerivative_modelSpace_apply (f : E → E) (x : {x // f x = x})
    (v : TangentSpace 𝓘(𝕜, E) x.val) :
    fixedPointDerivative 𝓘(𝕜, E) f x v = fderiv 𝕜 f x.val v := by
  rw [fixedPointDerivative_apply, mfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of the model space.
  rfl

/-- On a normed space, with its trivial chart, $`\det (1 - df_x)` at a fixed point is computed from
the Fréchet derivative. -/
theorem det_id_sub_fixedPointDerivative_modelSpace (f : E → E) (x : {x // f x = x}) :
    LinearMap.det (LinearMap.id - fixedPointDerivative 𝓘(𝕜, E) f x) =
      LinearMap.det (LinearMap.id - (fderiv 𝕜 f x.val : E →ₗ[𝕜] E)) := by
  congr 2
  exact LinearMap.ext (fixedPointDerivative_modelSpace_apply f x)

/-- *Nondegeneracy on a normed space.* If {lean}`f` has Fréchet derivative {lean}`D` at a fixed
point {lean}`x` of a normed space, with its trivial chart, then {lean}`x` is nondegenerate exactly
when $`1 - D` is injective. -/
theorem _root_.HasFDerivAt.isNondegenerateFixedPt_iff_injective_id_sub {f : E → E}
    {D : E →L[𝕜] E} {x : E} (hD : HasFDerivAt f D x) (hx : IsFixedPt f x) :
    IsNondegenerateFixedPt 𝓘(𝕜, E) f x ↔ Injective (ContinuousLinearMap.id 𝕜 E - D) := by
  rw [TauCeti.isNondegenerateFixedPt_iff, hD.hasMFDerivAt.mfderiv, injective_iff_map_eq_zero]
  simp only [hx, hD.hasMFDerivAt.mdifferentiableAt, true_and, sub_apply,
    ContinuousLinearMap.id_apply]
  -- The tangent space `TangentSpace 𝓘(𝕜, E) x` is `E` by definition.
  exact forall_congr' fun v ↦ imp_congr_left
    ⟨fun h ↦ sub_eq_zero.2 h.symm, fun h ↦ (sub_eq_zero.1 h).symm⟩

/-- *Nondegeneracy on a finite-dimensional space.* If {lean}`f` has Fréchet derivative {lean}`D` at
a fixed point {lean}`x` of a finite-dimensional normed space over a complete field, with its trivial
chart, then {lean}`x` is nondegenerate exactly when $`1 - D` is invertible. -/
theorem _root_.HasFDerivAt.isNondegenerateFixedPt_iff_isInvertible_id_sub [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] {f : E → E} {D : E →L[𝕜] E} {x : E} (hD : HasFDerivAt f D x)
    (hx : IsFixedPt f x) :
    IsNondegenerateFixedPt 𝓘(𝕜, E) f x ↔ (ContinuousLinearMap.id 𝕜 E - D).IsInvertible := by
  rw [hD.isNondegenerateFixedPt_iff_injective_id_sub hx]
  refine ⟨fun h ↦ ⟨(LinearEquiv.ofInjectiveEndo _ h).toContinuousLinearEquiv, by ext; simp⟩, ?_⟩
  rintro ⟨e, he⟩
  exact he ▸ e.injective

/-- At a nondegenerate fixed point {lean}`x` of a map {lean}`f` of a finite-dimensional normed space
over a complete field, with its trivial chart, the operator $`1 - Df(x)` is invertible. -/
theorem IsNondegenerateFixedPt.isInvertible_id_sub_fderiv [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] {f : E → E} {x : E} (h : IsNondegenerateFixedPt 𝓘(𝕜, E) f x) :
    (ContinuousLinearMap.id 𝕜 E - fderiv 𝕜 f x).IsInvertible :=
  ((mdifferentiableAt_iff_differentiableAt.1 h.mdifferentiableAt).hasFDerivAt
    |>.isNondegenerateFixedPt_iff_isInvertible_id_sub h.isFixedPt).1 h

/-- *The fixed-point derivative of an iterate.* If {lean}`f` is differentiable at a fixed point
{lean}`x`, the fixed-point derivative of $`f^n` at {lean}`x` is the {lean}`n`-th power of that of
{lean}`f`. -/
theorem fixedPointDerivative_iterate (x : {x // f x = x}) (hf : MDifferentiableAt I I f x.val)
    (n : ℕ) :
    fixedPointDerivative I f^[n] ⟨x.val, IsFixedPt.iterate x.property n⟩ =
      fixedPointDerivative I f x ^ n := by
  let D : TangentSpace I x.val →L[𝕜] TangentSpace I x.val := mfderiv I I f x.val
  have hD : HasMFDerivAt I I f x.val D := hf.hasMFDerivAt
  rw [(hD.iterate x.property n).fixedPointDerivative_eq, hD.fixedPointDerivative_eq,
    ContinuousLinearMap.toLinearMap_pow]

/-- *The return maps of the covers of a periodic orbit.* If {lean}`x` is a periodic point of
{lean}`f` of period {lean}`d` and $`f^d` is differentiable at {lean}`x`, the fixed-point derivative
of {lean}`f^[d * n]` at {lean}`x`, the return map of the {lean}`n`-fold cover of the orbit, is the
{lean}`n`-th power of the return map $`d(f^d)_x`. -/
theorem fixedPointDerivative_iterate_mul {d : ℕ} (hx : IsPeriodicPt f d x)
    (hf : MDifferentiableAt I I f^[d] x) (n : ℕ) :
    fixedPointDerivative I f^[d * n] ⟨x, (hx.mul_const n).eq⟩ =
      fixedPointDerivative I f^[d] ⟨x, hx.eq⟩ ^ n := by
  -- Transport the fixed-point derivative along the equation `f^[d * n] = (f^[d])^[n]`.
  have key : ∀ (g : M → M) (hg : g = f^[d]^[n]) (p : g x = x),
      fixedPointDerivative I g ⟨x, p⟩ = fixedPointDerivative I f^[d]^[n] ⟨x, hg ▸ p⟩ := by
    rintro _ rfl _
    rfl
  rw [key _ (iterate_mul f d n)]
  exact fixedPointDerivative_iterate ⟨x, hx.eq⟩ hf n

/-- *The return determinant depends only on the map and the point.* The determinant
$`\det (1 - d(g)_y)` at a fixed point {lean}`y` of {lean}`g` is unchanged when {lean}`g` and
{lean}`y` are replaced by equal ones, whatever the proofs that they are fixed. -/
theorem det_id_sub_fixedPointDerivative_congr {g g' : M → M} {y y' : M} (p : g y = y)
    (p' : g' y' = y') (hg : g = g') (hy : y = y') :
    LinearMap.det (LinearMap.id - fixedPointDerivative I g ⟨y, p⟩) =
      LinearMap.det (LinearMap.id - fixedPointDerivative I g' ⟨y', p'⟩) := by
  subst hg hy
  rfl

/-- *The return determinant at the next point of a periodic orbit.* Let {lean}`x` be a periodic
point of {lean}`f` of period $`n + 1`, with {lean}`f` differentiable at {lean}`x` and $`f^n`
differentiable at {lean}`f x`. Then $`\det (1 - d(f^{n + 1}))` is the same at {lean}`f x` as at
{lean}`x`. Writing $`X = df_x` and $`Y = d(f^n)_{f x}`, the two return maps are $`X Y` and $`Y X`,
and $`\det(1 - X(Y)) = \det(1 - Y(X))` ({name}`LinearMap.det_one_sub_comp_comm`). No invertibility
of $`df_x` is needed. -/
theorem det_id_sub_fixedPointDerivative_iterate_succ_apply [FiniteDimensional 𝕜 E] {n : ℕ}
    (hx : IsPeriodicPt f (n + 1) x) (hf : MDifferentiableAt I I f x)
    (hfn : MDifferentiableAt I I f^[n] (f x)) :
    LinearMap.det (LinearMap.id - fixedPointDerivative I f^[n + 1] ⟨f x, hx.apply.eq⟩) =
      LinearMap.det (LinearMap.id - fixedPointDerivative I f^[n + 1] ⟨x, hx.eq⟩) := by
  have hx' : f^[n] (f x) = x := (iterate_succ_apply f n x).symm.trans hx.eq
  -- The tangent spaces along the orbit are all the model space `E`.
  let X : E →L[𝕜] E := mfderiv I I f x
  let Y : E →L[𝕜] E := mfderiv I I f^[n] (f x)
  have hX : HasMFDerivAt I I f x X := hf.hasMFDerivAt
  have hY : HasMFDerivAt I I f^[n] (f x) Y := hfn.hasMFDerivAt
  have hX' : HasMFDerivAt I I f (f^[n] (f x)) X := by rw [hx']; exact hX
  -- At `x`, `f^[n + 1] = f^[n] ∘ f`; at `f x`, `f^[n + 1] = f ∘ f^[n]`.
  have h₀ : HasMFDerivAt I I f^[n + 1] x (Y.comp X) := by
    rw [iterate_succ]
    exact hY.comp x hX
  have h₁ : HasMFDerivAt I I f^[n + 1] (f x) (X.comp Y) := by
    rw [iterate_succ']
    exact hX'.comp (f x) hY
  rw [h₁.fixedPointDerivative_eq, h₀.fixedPointDerivative_eq]
  -- The goal lives on the tangent spaces at `x` and `f x`, both `E`; there `↑(X ∘L Y)` is
  -- `↑X ∘ₗ ↑Y` (`ContinuousLinearMap.toLinearMap_comp`) and `LinearMap.id` is `1`, by `rfl`.
  exact LinearMap.det_one_sub_comp_comm (R := 𝕜) (X : E →ₗ[𝕜] E) Y

/-- *The return determinant is constant along a periodic orbit.* If {lean}`x` is a periodic point of
period {lean}`n` of a map {lean}`f` differentiable at every point of the orbit of {lean}`x`, then
$`\det (1 - d(f^n))` is the same at every point $`f^j x` of that orbit. Over $`\mathbb{R}`, the
points of the orbit therefore have the same Lefschetz sign as fixed points of $`f^n`. -/
theorem det_id_sub_fixedPointDerivative_apply_iterate [FiniteDimensional 𝕜 E] {n : ℕ}
    (hx : IsPeriodicPt f n x) (hf : ∀ m, MDifferentiableAt I I f (f^[m] x)) (j : ℕ) :
    LinearMap.det (LinearMap.id -
        fixedPointDerivative I f^[n] ⟨f^[j] x, (hx.apply_iterate j).eq⟩) =
      LinearMap.det (LinearMap.id - fixedPointDerivative I f^[n] ⟨x, hx.eq⟩) := by
  rcases n with _ | n
  · -- The iterate `f^[0]` is the identity, whose fixed-point derivative is the identity.
    rw [(hasMFDerivAt_id (f^[j] x)).fixedPointDerivative_eq,
      (hasMFDerivAt_id x).fixedPointDerivative_eq]
    rfl
  induction j with
  | zero => rfl
  | succ j ih =>
    -- Move from `f^[j + 1] x = f (f^[j] x)` back to `f^[j] x`, then use the induction hypothesis.
    rw [det_id_sub_fixedPointDerivative_congr _ (hx.apply_iterate j).apply.eq rfl
      (iterate_succ_apply' f j x), ← ih]
    refine det_id_sub_fixedPointDerivative_iterate_succ_apply (hx.apply_iterate j) (hf j)
      (mdifferentiableAt_iterate fun m _ ↦ ?_)
    rw [← iterate_succ_apply' f j x, ← iterate_add_apply]
    exact hf _

/-- *Nondegeneracy as a determinant condition.* On a manifold modelled on a finite-dimensional
space, a fixed point {lean}`x` at which {lean}`f` is differentiable is nondegenerate exactly when
$`\det (1 - df_x) \ne 0`. -/
theorem isNondegenerateFixedPt_iff_det_id_sub_ne_zero [FiniteDimensional 𝕜 E]
    (x : {x // f x = x}) (hf : MDifferentiableAt I I f x.val) :
    IsNondegenerateFixedPt I f x.val ↔
      LinearMap.det (LinearMap.id - fixedPointDerivative I f x) ≠ 0 := by
  -- The tangent space is the model space `E`.
  have : FiniteDimensional 𝕜 (TangentSpace I x.val) := ‹FiniteDimensional 𝕜 E›
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  simp only [LinearMap.sub_apply, LinearMap.id_apply, fixedPointDerivative_apply]
  exact ⟨fun h v hv ↦ h.eq_zero_of_mfderiv_apply_eq (sub_eq_zero.1 hv).symm,
    fun h ↦ ⟨x.property, hf, fun v hv ↦ h v (sub_eq_zero.2 hv.symm)⟩⟩

/-- *Nondegeneracy up to a period as a determinant condition.* On a manifold modelled on a
finite-dimensional space, if {lean}`f` is nondegenerate up to period {lean}`N` and {lean}`x` is a
periodic point of positive period $`k \le N`, then $`\det (1 - d(f^k)_x) \ne 0`. -/
theorem IsNondegenerateUpToPeriod.det_id_sub_fixedPointDerivative_iterate_ne_zero
    [FiniteDimensional 𝕜 E] {N : ℕ} (h : IsNondegenerateUpToPeriod I f N) {k : ℕ} (hk : 0 < k)
    (hkN : k ≤ N) (hx : IsPeriodicPt f k x) :
    LinearMap.det (LinearMap.id - fixedPointDerivative I f^[k] ⟨x, hx.eq⟩) ≠ 0 :=
  have hnd := h.isNondegenerateFixedPt hk hkN hx
  (isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x, hx.eq⟩ hnd.mdifferentiableAt).1 hnd

/-- *Nondegeneracy is constant along a periodic orbit.* If {lean}`x` is a periodic point of period
{lean}`n` of a map {lean}`f` differentiable at every point of the orbit of {lean}`x`, then every
point $`f^j x` of the orbit is a nondegenerate fixed point of $`f^n` exactly when {lean}`x` is. -/
theorem isNondegenerateFixedPt_iterate_apply_iterate_iff [FiniteDimensional 𝕜 E] {n : ℕ}
    (hx : IsPeriodicPt f n x) (hf : ∀ m, MDifferentiableAt I I f (f^[m] x)) (j : ℕ) :
    IsNondegenerateFixedPt I f^[n] (f^[j] x) ↔ IsNondegenerateFixedPt I f^[n] x := by
  have hfj : MDifferentiableAt I I f^[n] (f^[j] x) :=
    mdifferentiableAt_iterate fun m _ ↦ by rw [← iterate_add_apply]; exact hf _
  rw [isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨f^[j] x, (hx.apply_iterate j).eq⟩ hfj,
    isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x, hx.eq⟩ (mdifferentiableAt_iterate
      fun m _ ↦ hf m), det_id_sub_fixedPointDerivative_apply_iterate hx hf j]

/-- *Nondegeneracy gives a nonzero determinant.* At a nondegenerate fixed point {lean}`x` of a
self-map {lean}`f` of a finite-dimensional normed space, with its trivial chart,
$`\det (1 - df_x) \ne 0`. -/
theorem IsNondegenerateFixedPt.det_one_sub_fderiv_ne_zero [FiniteDimensional 𝕜 E] {f : E → E}
    {x : E} (h : IsNondegenerateFixedPt 𝓘(𝕜, E) f x) : (1 - fderiv 𝕜 f x).det ≠ 0 := by
  have hdet := (isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x, h.isFixedPt⟩
    h.mdifferentiableAt).1 h
  rw [det_id_sub_fixedPointDerivative_modelSpace] at hdet
  -- `ContinuousLinearMap.det` is the determinant of the underlying linear map, and `1` is `id`.
  simpa [ContinuousLinearMap.det, Module.End.one_eq_id] using hdet

/-- *Nondegeneracy read in a partial diffeomorphism, by determinants.* Let {lean}`c` be a partial
diffeomorphism of nonzero regularity from {lean}`M` to its finite-dimensional model space {lean}`E`,
and {lean}`x` a point of its source fixed by a map {lean}`f` continuous at {lean}`x`. If the
expression $`c \circ f \circ c^{-1}` of {lean}`f` is differentiable at {lean}`c x`, then {lean}`x`
is a nondegenerate fixed point of {lean}`f` exactly when
$`\det (1 - D(c \circ f \circ c^{-1})(c x)) \ne 0`. -/
theorem _root_.PartialDiffeomorph.isNondegenerateFixedPt_iff_det_id_sub_fderiv_ne_zero
    [FiniteDimensional 𝕜 E] {n : ℕ∞ω} (c : PartialDiffeomorph I 𝓘(𝕜, E) M E n) (hn : n ≠ 0)
    (hx : x ∈ c.source) (hf : ContinuousAt f x) (hfx : f x = x)
    (hd : DifferentiableAt 𝕜 (c ∘ f ∘ c.symm) (c x)) :
    IsNondegenerateFixedPt I f x ↔
      (ContinuousLinearMap.id 𝕜 E - fderiv 𝕜 (c ∘ f ∘ c.symm) (c x)).det ≠ 0 := by
  have hcx : c.symm (c x) = x := c.left_inv hx
  have hfix : IsFixedPt (c ∘ f ∘ c.symm) (c x) := by
    rw [IsFixedPt, comp_apply, comp_apply, hcx, hfx]
  -- Read on the normed space `E`, nondegeneracy is the determinant condition.
  have hdet : IsNondegenerateFixedPt 𝓘(𝕜, E) (c ∘ f ∘ c.symm) (c x) ↔
      (ContinuousLinearMap.id 𝕜 E - fderiv 𝕜 (c ∘ f ∘ c.symm) (c x)).det ≠ 0 := by
    rw [isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨c x, hfix⟩ hd.mdifferentiableAt,
      det_id_sub_fixedPointDerivative_modelSpace]
    simp [ContinuousLinearMap.det]
  rw [← hdet]
  refine ⟨fun h ↦ c.symm.isNondegenerateFixedPt_of_eventuallyEq_symm_comp hn (c.map_source hx)
    EventuallyEq.rfl (by rwa [hcx]), fun h ↦
    c.isNondegenerateFixedPt_of_eventuallyEq_symm_comp hn hx ?_ h⟩
  -- Near `x`, `f` is `c⁻¹ ∘ (c ∘ f ∘ c⁻¹) ∘ c`, since `x` and `f x` lie in the source of `c`.
  filter_upwards [c.open_source.mem_nhds hx,
    hf.eventually (c.open_source.mem_nhds (hfx.symm ▸ hx))] with y hy hfy
  have hcy : c.symm (c y) = y := c.left_inv hy
  have hcfy : c.symm (c (f y)) = f y := c.left_inv hfy
  simp only [comp_apply, hcy, hcfy]

/-- On a compact manifold over a complete field (whose model space is then finite-dimensional when
the manifold is nonempty), a continuous map that is differentiable at its fixed points, with
$`\det (1 - df_x) \ne 0` at each of them, has only finitely many fixed points. -/
theorem finite_fixedPoints_of_det_id_sub_ne_zero [CompleteSpace 𝕜]
    [CompactSpace M] [T2Space M] (hf : Continuous f)
    (hdf : ∀ x : {x // f x = x}, MDifferentiableAt I I f x.val)
    (h : ∀ x : {x // f x = x}, LinearMap.det (LinearMap.id - fixedPointDerivative I f x) ≠ 0) :
    (fixedPoints f).Finite := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact Set.toFinite _
  have : FiniteDimensional 𝕜 E := FiniteDimensional.of_locallyCompact_manifold (M := M) I
  exact finite_fixedPoints_of_isNondegenerateFixedPt hf fun x hx ↦
    (isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x, hx⟩ (hdf ⟨x, hx⟩)).2 (h ⟨x, hx⟩)

/-- *$`\det (1 - df_x)` is intrinsic.* If {lean}`f` is continuous at a fixed point {lean}`x`, then
in any extended chart whose source contains {lean}`x`, the derivative of the coordinate expression
of {lean}`f` at {lean}`x` within the range of the model has the same $`\det (1 - \cdot)` as the
fixed-point derivative of {lean}`f` at {lean}`x`: the two endomorphisms are conjugate by the
derivative of the transition map. Over $`\mathbb{R}`, at a nondegenerate fixed point in the interior
of the manifold, the sign of this determinant is the local Lefschetz number. -/
theorem det_id_sub_fderivWithin_extChartAt_comp_extChartAt_symm [IsManifold I 1 M] {x' : M}
    (x : {x // f x = x}) (hf : ContinuousAt f x.val)
    (hx' : x.val ∈ (extChartAt I x').source) :
    LinearMap.det (LinearMap.id -
        (fderivWithin 𝕜 (extChartAt I x' ∘ f ∘ (extChartAt I x').symm) (range I)
          (extChartAt I x' x.val) : E →ₗ[𝕜] E)) =
      LinearMap.det (LinearMap.id - fixedPointDerivative I f x) := by
  obtain ⟨x, hx⟩ := x
  let D : E →L[𝕜] E := mfderiv I I f x
  set T := tangentCoordChange I x x' x
  set T' := tangentCoordChange I x' x x
  -- The derivatives `T` and `T'` of the transition maps between the charts at `x` and `x'` are
  -- mutually inverse, so they form a linear equivalence `e`.
  have hTT' : (T : E →ₗ[𝕜] E) ∘ₗ (T' : E →ₗ[𝕜] E) = LinearMap.id := LinearMap.ext fun v ↦
    (tangentCoordChange_comp ⟨⟨hx', mem_extChartAt_source x⟩, hx'⟩).trans
      (tangentCoordChange_self hx')
  have hT'T : (T' : E →ₗ[𝕜] E) ∘ₗ (T : E →ₗ[𝕜] E) = LinearMap.id := LinearMap.ext fun v ↦
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx'⟩, mem_extChartAt_source x⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source x))
  let e : E ≃ₗ[𝕜] E := .ofLinearMap _ _ hTT' hT'T
  -- In the chart at `x'`, the derivative of `f` at `x` is `T ∘ D ∘ T'`.
  have hchart : fderivWithin 𝕜 (extChartAt I x' ∘ f ∘ (extChartAt I x').symm) (range I)
      (extChartAt I x' x) = T ∘L D ∘L T' := by
    have hT₀ : tangentCoordChange I (f x) x' (f x) = T := by rw [hx]
    rw [hf.fderivWithin_extChartAt_comp_extChartAt_symm hx' (by rwa [hx]), hT₀]
    -- `D` is `mfderiv I I f x` by definition.
    rfl
  -- So `1 - T ∘ D ∘ T'` is the conjugate of `1 - D` by `e`.
  have hconj : LinearMap.id - ((T ∘L D ∘L T' : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      (e : E →ₗ[𝕜] E) ∘ₗ (LinearMap.id - (D : E →ₗ[𝕜] E)) ∘ₗ (e.symm : E →ₗ[𝕜] E) := by
    ext v
    simpa [e] using congr(($hTT'.symm) v)
  rw [hchart, hconj, LinearMap.det_conj]
  -- Both sides are `det (1 - D)`, computed on `E` and on `T_x M`, which is `E` by definition.
  congr 2
  exact LinearMap.ext fun v ↦ (fixedPointDerivative_apply (I := I) (f := f) ⟨x, hx⟩ v).symm

/-- *Nondegeneracy read in a chart.* Let {lean}`x` be a fixed point of {lean}`f`, at which {lean}`f`
is differentiable, lying in the extended chart at {lean}`x'`. If the coordinate expression of
{lean}`f` in that chart has derivative {lean}`B` at {lean}`x` within the range of the model, then
{lean}`x` is nondegenerate exactly when $`B - 1` is injective. The manifold may have boundary or
corners. -/
theorem isNondegenerateFixedPt_iff_injective_sub_id_of_hasFDerivWithinAt [FiniteDimensional 𝕜 E]
    [IsManifold I 1 M] {x' : M} (hx : IsFixedPt f x) (hf : MDifferentiableAt I I f x)
    (hsrc : x ∈ (extChartAt I x').source) {B : E →L[𝕜] E}
    (hB : HasFDerivWithinAt (extChartAt I x' ∘ f ∘ (extChartAt I x').symm) B (range I)
      (extChartAt I x' x)) :
    IsNondegenerateFixedPt I f x ↔ Injective (B - ContinuousLinearMap.id 𝕜 E) := by
  have hfd : fderivWithin 𝕜 (extChartAt I x' ∘ f ∘ (extChartAt I x').symm) (range I)
      (extChartAt I x' x) = B :=
    hB.fderivWithin (I.uniqueDiffOn _
      (extChartAt_target_subset_range x' ((extChartAt I x').map_source hsrc)))
  have : FiniteDimensional 𝕜 (TangentSpace I x) := ‹FiniteDimensional 𝕜 E›
  rw [isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x, hx⟩ hf,
    ← det_id_sub_fderivWithin_extChartAt_comp_extChartAt_symm ⟨x, hx⟩ hf.continuousAt hsrc, hfd, Ne,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot',
    injective_iff_map_eq_zero]
  -- Both sides say that `B` fixes no nonzero vector.
  refine forall_congr' fun w ↦ imp_congr_left ?_
  rw [← neg_eq_zero]
  simp

/-! ### The fixed-point determinant and the Lefschetz sign

The determinant $`\det (1 - df_x)`, with $`df_x` read by {name}`mfderiv` in the charts at $`x` and
$`f(x)`, is {forward}`TauCeti.fixedPointDet` of $`I`, $`f` and $`x`; over $`\mathbb{R}`, the sign
{forward}`TauCeti.fixedPointSign` of $`I`, $`f` and $`x` is $`1` when it is positive and $`-1`
otherwise. At a fixed point the two charts coincide, so {forward}`fixedPointDet` is the determinant
of $`1` minus the fixed-point derivative, and the API above applies to it. -/

section Det

variable (I) in
/-- The *fixed-point determinant* $`\det (1 - df_x)` of $`f : M \to M` at {lean}`x`, with the
differential $`df_x` read by {name}`mfderiv` in the charts at {lean}`x` and at {lean}`f x`. At a
fixed point these charts coincide, so it is the determinant of $`1 - df_x` for the fixed-point
derivative, an endomorphism of $`T_x M`
({forward}`TauCeti.fixedPointDet_eq_det_id_sub_fixedPointDerivative`), and it does not depend on the
chart ({forward}`TauCeti.fixedPointDet_eq_det_id_sub_fderivWithin_extChartAt`). When {lean}`f` is
not differentiable at {lean}`x` the differential is zero and {lean}`fixedPointDet I f x = 1`. -/
noncomputable def fixedPointDet (f : M → M) (x : M) : 𝕜 :=
  LinearMap.det (LinearMap.id - (mfderiv I I f x).toLinearMap)

/-- {lean}`fixedPointDet I f x` is the determinant of $`1 - df_x`, for the differential read in the
charts at {lean}`x` and {lean}`f x`. -/
theorem fixedPointDet_def (f : M → M) (x : M) :
    fixedPointDet I f x =
      LinearMap.det (LinearMap.id - (mfderiv I I f x).toLinearMap) :=
  (rfl)

/-- If {lean}`f` has differential {lean}`D` at {lean}`x`, then {lean}`fixedPointDet I f x`
$`= \det (1 - D)`.
-/
theorem _root_.HasMFDerivAt.fixedPointDet_eq {D : E →L[𝕜] E} (hD : HasMFDerivAt I I f x D) :
    fixedPointDet I f x = LinearMap.det (LinearMap.id - (D : E →ₗ[𝕜] E)) := by
  rw [fixedPointDet_def, hD.mfderiv]
  -- The two sides differ only in reading the tangent spaces at `x` and `f x` as `E`.
  rfl

/-- If {lean}`f` has differential {lean}`D` at {lean}`x`, then {lean}`fixedPointDet I f x` is the
determinant {lean}`ContinuousLinearMap.det (1 - D)` of the continuous endomorphism $`1 - D`. -/
theorem _root_.HasMFDerivAt.fixedPointDet_eq_det_one_sub {D : E →L[𝕜] E}
    (hD : HasMFDerivAt I I f x D) : fixedPointDet I f x = (1 - D).det := by
  rw [hD.fixedPointDet_eq, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id]

/-- Where {lean}`f` is not differentiable its differential is zero, so
{lean}`fixedPointDet I f x = 1`. -/
theorem fixedPointDet_eq_one_of_not_mdifferentiableAt (hf : ¬MDifferentiableAt I I f x) :
    fixedPointDet I f x = 1 := by
  rw [fixedPointDet_def, mfderiv_zero_of_not_mdifferentiableAt hf]
  -- The zero map between the tangent spaces at `x` and `f x` is the zero map of `E`.
  exact (congrArg LinearMap.det (sub_zero LinearMap.id)).trans LinearMap.det_id

/-- On a zero-dimensional model space the determinant of every endomorphism is $`1`, so
{lean}`fixedPointDet I f x = 1`. -/
theorem fixedPointDet_eq_one_of_subsingleton [Subsingleton E] : fixedPointDet I f x = 1 :=
  -- The tangent space at `x` is the model space `E`.
  have : Subsingleton (TangentSpace I x) := ‹Subsingleton E›
  LinearMap.det_eq_one_of_subsingleton _

/-- At a fixed point {lean}`x`, {lean}`fixedPointDet I f x` is $`\det (1 - df_x)` for the
fixed-point derivative, the differential viewed as an endomorphism of $`T_x M`. -/
theorem fixedPointDet_eq_det_id_sub_fixedPointDerivative (hx : IsFixedPt f x) :
    fixedPointDet I f x = LinearMap.det (LinearMap.id - fixedPointDerivative I f ⟨x, hx⟩) := by
  rw [fixedPointDet_def]
  congr 2
  exact LinearMap.ext fun v ↦ (fixedPointDerivative_apply (I := I) ⟨x, hx⟩ v).symm

/-- On a normed space, with its trivial chart, {name}`fixedPointDet` is $`\det (1 - f')` for the
Fréchet derivative $`f'` of {lean}`f`. -/
@[simp]
theorem fixedPointDet_modelSpace (f : E → E) (x : E) :
    fixedPointDet 𝓘(𝕜, E) f x = LinearMap.det (LinearMap.id - (fderiv 𝕜 f x : E →ₗ[𝕜] E)) := by
  rw [fixedPointDet_def, mfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of the model space.
  rfl

/-- *{name}`fixedPointDet` is intrinsic.* If {lean}`f` is continuous at a fixed point {lean}`x`,
then {lean}`fixedPointDet I f x` is $`\det (1 - B)` for the derivative $`B` at {lean}`x`, within the
range of the model, of the coordinate expression of {lean}`f` in any extended chart whose source
contains {lean}`x`. The manifold may have boundary or corners. -/
theorem fixedPointDet_eq_det_id_sub_fderivWithin_extChartAt [IsManifold I 1 M] {x' : M}
    (hx : IsFixedPt f x) (hf : ContinuousAt f x) (hx' : x ∈ (extChartAt I x').source) :
    fixedPointDet I f x = LinearMap.det (LinearMap.id -
      (fderivWithin 𝕜 (extChartAt I x' ∘ f ∘ (extChartAt I x').symm) (range I)
        (extChartAt I x' x) : E →ₗ[𝕜] E)) := by
  rw [fixedPointDet_eq_det_id_sub_fixedPointDerivative hx,
    det_id_sub_fderivWithin_extChartAt_comp_extChartAt_symm ⟨x, hx⟩ hf hx']

/-- *{name}`fixedPointDet` is invariant under conjugation by a diffeomorphism.* If a diffeomorphism
{lean}`Φ` intertwines {lean}`f` and {lean}`g`, $`\Phi \circ f = g \circ \Phi`, and {lean}`x` is a
fixed point of {lean}`f`, then {lean}`fixedPointDet J g (Φ x) = fixedPointDet I f x`: the
differential of {lean}`Φ` at {lean}`x` conjugates $`df_x` to $`dg_{\Phi x}`. No differentiability of
{lean}`f` is needed, since {lean}`g` is differentiable at {lean}`Φ x` exactly when {lean}`f` is
differentiable at {lean}`x`. -/
theorem _root_.Diffeomorph.fixedPointDet_eq_of_semiconj {F H' N : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {g : N → N}
    (h : Semiconj Φ f g) (hx : IsFixedPt f x) :
    fixedPointDet J g (Φ x) = fixedPointDet I f x := by
  -- The tangent spaces of `M` and `N` are the model spaces `E` and `F`; read the differentials
  -- of `f`, `g` and `Φ` there.
  let A : E →L[𝕜] E := mfderiv I I f x
  let B : F →L[𝕜] F := mfderiv J J g (Φ x)
  let T : E →L[𝕜] F := mfderiv I J Φ x
  have hA : fixedPointDet I f x = LinearMap.det (LinearMap.id - (A : E →ₗ[𝕜] E)) := rfl
  have hB : fixedPointDet J g (Φ x) = LinearMap.det (LinearMap.id - (B : F →ₗ[𝕜] F)) := rfl
  -- At the fixed point `x`, the differential of `Φ` at `f x` is `T`.
  have hΦ : (mfderiv I J Φ (f x) : E →L[𝕜] F) = T := by rw [hx.eq]
  -- The differential `T` of `Φ` is a linear equivalence `e`.
  let e : E ≃ₗ[𝕜] F := (Φ.mfderivToContinuousLinearEquiv hn x).toLinearEquiv
  have he (w : E) : e w = T w :=
    congrArg (fun L : E →L[𝕜] F ↦ L w) (Φ.mfderivToContinuousLinearEquiv_coe hn)
  -- So `1 - B` is the conjugate of `1 - A` by `e`.
  have hconj : LinearMap.id - (B : F →ₗ[𝕜] F) =
      (e : E →ₗ[𝕜] F) ∘ₗ (LinearMap.id - (A : E →ₗ[𝕜] E)) ∘ₗ (e.symm : F →ₗ[𝕜] E) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨w, rfl⟩ := e.surjective v
    -- Differentiating `Φ ∘ f = g ∘ Φ` at `x` gives `B (T w) = T (A w)`.
    have hw : B (T w) = T (A w) :=
      (Φ.mfderiv_apply_mfderiv_of_comp_eventuallyEq hn (.of_forall h) w).trans
        (congrArg (fun L : E →L[𝕜] F ↦ L (A w)) hΦ)
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, map_sub,
          ContinuousLinearMap.coe_coe]
    simp only [he]
    exact congrArg (T w - ·) hw
  rw [hB, hconj, LinearMap.det_conj, hA]

/-- *Nondegeneracy as a determinant condition.* On a manifold modelled on a finite-dimensional
space, a fixed point {lean}`x` at which {lean}`f` is differentiable is nondegenerate exactly when
{lean}`fixedPointDet I f x ≠ 0`. Differentiability is needed: without it
{lean}`fixedPointDet I f x = 1`. -/
theorem fixedPointDet_ne_zero_iff [FiniteDimensional 𝕜 E] (hx : IsFixedPt f x)
    (hf : MDifferentiableAt I I f x) :
    fixedPointDet I f x ≠ 0 ↔ IsNondegenerateFixedPt I f x := by
  rw [fixedPointDet_eq_det_id_sub_fixedPointDerivative hx,
    isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x, hx⟩ hf]

/-- At a nondegenerate fixed point, on a manifold modelled on a finite-dimensional space,
{lean}`fixedPointDet I f x ≠ 0`. -/
theorem IsNondegenerateFixedPt.fixedPointDet_ne_zero [FiniteDimensional 𝕜 E]
    (h : IsNondegenerateFixedPt I f x) : fixedPointDet I f x ≠ 0 :=
  (fixedPointDet_ne_zero_iff h.isFixedPt h.mdifferentiableAt).2 h

/-- *The fixed-point determinant of an iterate.* If {lean}`f` is differentiable at a fixed point
{lean}`x`, then {forward}`TauCeti.fixedPointDet` of $`I`, $`f^n` and $`x` equals $`\det (1 - D^n)`
for the fixed-point derivative $`D` of {lean}`f` at {lean}`x`. -/
theorem fixedPointDet_iterate (hx : IsFixedPt f x) (hf : MDifferentiableAt I I f x) (n : ℕ) :
    fixedPointDet I f^[n] x =
      LinearMap.det (LinearMap.id - fixedPointDerivative I f ⟨x, hx⟩ ^ n) := by
  rw [fixedPointDet_eq_det_id_sub_fixedPointDerivative (hx.iterate n),
    fixedPointDerivative_iterate ⟨x, hx⟩ hf]

/-- *The fixed-point determinant is constant along a periodic orbit.* If {lean}`x` is a periodic
point of period {lean}`n` of a map {lean}`f` differentiable at every point of the orbit of
{lean}`x`, then {lean}`fixedPointDet I f^[n]` takes the same value at every point $`f^j x` of that
orbit. -/
theorem fixedPointDet_iterate_apply_iterate [FiniteDimensional 𝕜 E] {n : ℕ}
    (hx : IsPeriodicPt f n x) (hf : ∀ m, MDifferentiableAt I I f (f^[m] x)) (j : ℕ) :
    fixedPointDet I f^[n] (f^[j] x) = fixedPointDet I f^[n] x := by
  rw [fixedPointDet_eq_det_id_sub_fixedPointDerivative (hx.apply_iterate j),
    fixedPointDet_eq_det_id_sub_fixedPointDerivative hx,
    det_id_sub_fixedPointDerivative_apply_iterate hx hf j]

end Det

end TauCeti

/-! ### The Lefschetz sign of a fixed point -/

namespace TauCeti

section Sign

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → M} {x : M}

variable (I) in
/-- The *Lefschetz sign* of $`f : M \to M` at {lean}`x`: $`1` when {lean}`fixedPointDet I f x`
$`= \det (1 - df_x)` is positive and $`-1` otherwise. At a nondegenerate fixed point it is the sign
of $`\det (1 - df_x)` ({forward}`TauCeti.fixedPointSign_eq_sign`), the contribution of the fixed
point to the Lefschetz fixed-point formula. -/
noncomputable def fixedPointSign (f : M → M) (x : M) : ℤ :=
  if 0 < fixedPointDet I f x then 1 else -1

/-- {lean}`fixedPointSign I f x` is $`1` when {lean}`fixedPointDet I f x` is positive and $`-1`
otherwise. -/
theorem fixedPointSign_def (f : M → M) (x : M) :
    fixedPointSign I f x = if 0 < fixedPointDet I f x then 1 else -1 :=
  (rfl)

theorem fixedPointSign_eq_one_iff : fixedPointSign I f x = 1 ↔ 0 < fixedPointDet I f x := by
  rw [fixedPointSign_def]
  split_ifs with h <;> simp [h]

theorem fixedPointSign_eq_neg_one_iff : fixedPointSign I f x = -1 ↔ fixedPointDet I f x ≤ 0 := by
  rw [fixedPointSign_def]
  split_ifs with h
  · simp [h.not_ge]
  · simp [not_lt.mp h]

/-- Where {lean}`fixedPointDet I f x ≠ 0`, the Lefschetz sign is the sign of
{lean}`fixedPointDet I f x`. -/
theorem fixedPointSign_eq_sign (h : fixedPointDet I f x ≠ 0) :
    fixedPointSign I f x = SignType.sign (fixedPointDet I f x) := by
  rw [fixedPointSign_def]
  split_ifs with hpos
  · simp [hpos]
  · simp [sign_neg (lt_of_le_of_ne (not_lt.mp hpos) h)]

/-- At a nondegenerate fixed point, on a manifold modelled on a finite-dimensional space, the
Lefschetz sign is the sign of $`\det (1 - df_x)`. -/
theorem IsNondegenerateFixedPt.fixedPointSign_eq_sign [FiniteDimensional ℝ E]
    (h : IsNondegenerateFixedPt I f x) :
    fixedPointSign I f x = SignType.sign (fixedPointDet I f x) :=
  TauCeti.fixedPointSign_eq_sign h.fixedPointDet_ne_zero

/-- On a zero-dimensional model space every point has Lefschetz sign $`1`. -/
theorem fixedPointSign_eq_one_of_subsingleton [Subsingleton E] : fixedPointSign I f x = 1 :=
  fixedPointSign_eq_one_iff.2 (by rw [fixedPointDet_eq_one_of_subsingleton]; exact one_pos)

/-- *The Lefschetz sign is invariant under conjugation by a diffeomorphism*, whether or not the
diffeomorphism preserves an orientation. -/
theorem _root_.Diffeomorph.fixedPointSign_eq_of_semiconj {F H' N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {g : N → N}
    (h : Semiconj Φ f g) (hx : IsFixedPt f x) :
    fixedPointSign J g (Φ x) = fixedPointSign I f x := by
  rw [fixedPointSign_def, fixedPointSign_def, Φ.fixedPointDet_eq_of_semiconj hn h hx]

/-- *The Lefschetz sign is constant along a periodic orbit.* If {lean}`x` is a periodic point of
period {lean}`n` of a map {lean}`f` differentiable at every point of the orbit of {lean}`x`, then
all points $`f^j x` of the orbit have the same Lefschetz sign as fixed points of $`f^n`. -/
theorem fixedPointSign_iterate_apply_iterate [FiniteDimensional ℝ E] {n : ℕ}
    (hx : IsPeriodicPt f n x) (hf : ∀ m, MDifferentiableAt I I f (f^[m] x)) (j : ℕ) :
    fixedPointSign I f^[n] (f^[j] x) = fixedPointSign I f^[n] x := by
  rw [fixedPointSign_def, fixedPointSign_def, fixedPointDet_iterate_apply_iterate hx hf j]

/-- *The Lefschetz signs of the iterates form a geometric sequence.* Let {lean}`x` be a fixed point
of {lean}`f`, at which {lean}`f` is differentiable with fixed-point derivative $`D`, and suppose
{lean}`x` is a nondegenerate fixed point of {lean}`f^[k + 1]`. Then the Lefschetz sign of
{lean}`f^[k + 1]` at {lean}`x` is that of {lean}`f` times $`\sigma^k`, with ratio
$`\sigma = (-1)^i_-`, where $`i_-` counts the real roots of the characteristic polynomial of $`D` in
$`(-\infty, -1)`, with multiplicity. -/
theorem fixedPointSign_iterate_succ [FiniteDimensional ℝ E] (hx : IsFixedPt f x)
    (hf : MDifferentiableAt I I f x) {k : ℕ} (h : IsNondegenerateFixedPt I f^[k + 1] x) :
    fixedPointSign I f^[k + 1] x = fixedPointSign I f x *
      (-1) ^ (k * ((fixedPointDerivative I f ⟨x, hx⟩).charpoly.roots.filter (· < -1)).card) := by
  -- The tangent space is the model space `E`.
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  set D := fixedPointDerivative I f ⟨x, hx⟩
  have hk : (1 - D ^ (k + 1)).det ≠ 0 := by
    have := h.fixedPointDet_ne_zero
    rwa [fixedPointDet_iterate hx hf, ← Module.End.one_eq_id] at this
  rw [h.fixedPointSign_eq_sign, (h.of_iterate hf hx).fixedPointSign_eq_sign,
    fixedPointDet_iterate hx hf, fixedPointDet_eq_det_id_sub_fixedPointDerivative hx,
    ← Module.End.one_eq_id, D.sign_det_one_sub_pow_succ k hk]
  simp [D, pow_mul']

/-- *The Lefschetz signs of the iterates from the eigenvalues.* Let {lean}`x` be a fixed point of
{lean}`f`, at which {lean}`f` is differentiable with fixed-point derivative $`D`, and suppose
{lean}`fixedPointDet I f^[k] x ≠ 0`. Then the Lefschetz sign of $`f^k` at {lean}`x` is
$`(-1)^i_+ \cdot (-1)^{(k + 1) \cdot i_-}`, where $`i_+` and $`i_-` count the real roots of the
characteristic polynomial of $`D` in $`(1, \infty)` and in $`(-\infty, -1)`, with multiplicity. -/
theorem fixedPointSign_iterate [FiniteDimensional ℝ E] (hx : IsFixedPt f x)
    (hf : MDifferentiableAt I I f x) {k : ℕ} (h : fixedPointDet I f^[k] x ≠ 0) :
    fixedPointSign I f^[k] x =
      (-1) ^ ((fixedPointDerivative I f ⟨x, hx⟩).charpoly.roots.filter (1 < ·)).card *
        (-1) ^ ((k + 1) *
          ((fixedPointDerivative I f ⟨x, hx⟩).charpoly.roots.filter (· < -1)).card) := by
  -- The tangent space is the model space `E`.
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  set D := fixedPointDerivative I f ⟨x, hx⟩
  have hk : (1 - D ^ k).det ≠ 0 := by
    rwa [fixedPointDet_iterate hx hf, ← Module.End.one_eq_id] at h
  rw [fixedPointSign_eq_sign h, fixedPointDet_iterate hx hf, ← Module.End.one_eq_id,
    D.sign_det_one_sub_pow k hk]
  simp

/-- *The Lefschetz sign from the eigenvalues.* At a nondegenerate fixed point {lean}`x` of
{lean}`f`, on a manifold modelled on a finite-dimensional real space, the Lefschetz sign is
$`(-1)^i_+`, where $`i_+` counts the real roots of the characteristic polynomial of the fixed-point
derivative in $`(1, \infty)`, with multiplicity. -/
theorem IsNondegenerateFixedPt.fixedPointSign_eq [FiniteDimensional ℝ E]
    (h : IsNondegenerateFixedPt I f x) :
    fixedPointSign I f x =
      (-1) ^ ((fixedPointDerivative I f ⟨x, h.isFixedPt⟩).charpoly.roots.filter (1 < ·)).card := by
  -- The tangent space is the model space `E`.
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hdet := h.fixedPointDet_ne_zero
  rw [fixedPointDet_eq_det_id_sub_fixedPointDerivative h.isFixedPt, ← Module.End.one_eq_id] at hdet
  rw [h.fixedPointSign_eq_sign, fixedPointDet_eq_det_id_sub_fixedPointDerivative h.isFixedPt,
    ← Module.End.one_eq_id, LinearMap.sign_det_one_sub _ hdet]
  simp

end Sign

/-! ### Examples

On $`\mathbb{R}`, the fixed point $`0` of $`x \mapsto -x` has $`\det (1 - df_0) = 2` and Lefschetz
sign $`1`, and that of $`x \mapsto 2 \cdot x` has $`\det (1 - df_0) = -1` and Lefschetz sign $`-1`.
-/

example : fixedPointDet 𝓘(ℝ, ℝ) (fun x : ℝ ↦ -x) 0 = 2 := by
  have h : fderiv ℝ (fun x : ℝ ↦ -x) 0 = -ContinuousLinearMap.id ℝ ℝ :=
    (hasFDerivAt_id (0 : ℝ)).neg.fderiv
  rw [fixedPointDet_modelSpace, h]
  norm_num [sub_neg_eq_add, ← two_smul ℝ LinearMap.id, LinearMap.det_smul]

example : fixedPointSign 𝓘(ℝ, ℝ) (fun x : ℝ ↦ -x) 0 = 1 := by
  have h : fderiv ℝ (fun x : ℝ ↦ -x) 0 = -ContinuousLinearMap.id ℝ ℝ :=
    (hasFDerivAt_id (0 : ℝ)).neg.fderiv
  rw [fixedPointSign_eq_one_iff, fixedPointDet_modelSpace, h]
  norm_num [sub_neg_eq_add, ← two_smul ℝ LinearMap.id, LinearMap.det_smul]

example : fixedPointDet 𝓘(ℝ, ℝ) (fun x : ℝ ↦ 2 * x) 0 = -1 := by
  norm_num

example : fixedPointSign 𝓘(ℝ, ℝ) (fun x : ℝ ↦ 2 * x) 0 = -1 :=
  fixedPointSign_eq_neg_one_iff.2 (by norm_num)

end TauCeti
