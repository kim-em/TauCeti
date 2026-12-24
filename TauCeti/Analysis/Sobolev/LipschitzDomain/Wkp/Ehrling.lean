/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import scripts.DocRoles

set_option doc.verso true

/-!
# Interpolation inequalities on bounded Lipschitz domains

Let $`\Omega` be a bounded open subset of a finite-dimensional real inner product space $`F`, such
as {forward_lean}`EuclideanSpace ℝ (Fin n)`, satisfying the intrinsic Lipschitz-domain condition
$`\Omega \subseteq F` is a Lipschitz domain with respect to $`E`, let $`\mu` be an additive Haar
measure on $`F` and let $`1 \le p \le \infty`. This file proves the interpolation inequalities of
$`W^{k,p}(\Omega)` up to the boundary: every intermediate norm is bounded by an arbitrarily small
multiple of a higher norm plus a multiple of the $`L^p` norm. For instance, for every
$`\varepsilon > 0` there is $`C` with

$`\|\nabla u\|_{L^p(\Omega)} \le \varepsilon \|D^2u\|_{L^p(\Omega)} + C \|u\|_{L^p(\Omega)}` for all
$`u \in W^{2,p}(\Omega)`.

No boundary condition is imposed on $`u`. The constant $`C` depends on $`\Omega`, $`k`, $`p` and
$`\varepsilon`, and is not explicit. For functions vanishing on the boundary or on the whole space
the same inequality holds with an explicit constant
({name (scope := "TauCeti.Analysis.Sobolev.Wkp.Interpolation")}`TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule`
and
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.Interpolation")}`TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le`);
between concentric balls it holds with cutoff terms
({name (scope := "TauCeti.Analysis.Sobolev.Wkp.Interpolation")}`TauCeti.Wkp.exists_lpNorm_gradient_ball_le`).
Up to the boundary, without a boundary condition, some regularity of $`\Omega` is needed; here it is
supplied by the Lipschitz hypothesis through Rellich–Kondrachov.

These inequalities absorb lower-order terms in global a priori estimates. A global estimate of a
second-order operator $`L` on a domain usually comes first in the form
$`\|D^2u\| \le C (\|L u\| + \|\nabla u\| + \|u\|)`, the lower-order terms being produced by boundary
charts and cutoffs;
{forward}`TauCeti.Wkp.exists_norm_le_of_norm_iteratedGradient_le_of_isLipschitzDomain` turns any
estimate of this shape into $`\|u\|_{W^{2,p}} \le C' (\|L u\| + \|u\|_{L^p})`, and likewise at every
order.

The inequalities hold on every open set where forgetting the highest weak derivative is compact
({name}`TauCeti.Wkp.exists_norm_toOrderL_le_of_isCompactOperator`,
{name}`TauCeti.Wkp.exists_norm_lowerOrder_le_of_isCompactOperator`,
{name}`TauCeti.Wkp.exists_norm_iteratedGradient_lowerOrder_le_of_isCompactOperator` and
{name}`TauCeti.Wkp.exists_norm_le_of_norm_iteratedGradient_le_of_isCompactOperator`, by Ehrling's
inequality). This file supplies that compactness up to the boundary from the higher-order
Rellich–Kondrachov theorem
{name}`TauCeti.Wkp.isCompactOperator_lowerOrderL_of_isLipschitzDomain` and its consequence
{name}`TauCeti.Wkp.isCompactOperator_toOrderL_of_isLipschitzDomain`.

## Main declarations

* {forward}`TauCeti.Wkp.exists_norm_toOrderL_le_of_isLipschitzDomain`: Ehrling's inequality
  $`\|u\|_{W^{j,p}} \le \varepsilon \|u\|_{W^{k,p}} + C \|u\|_{L^p}` for $`j < k`.
* {forward}`TauCeti.Wkp.exists_norm_lowerOrder_le_of_isLipschitzDomain`: the lower-order part is
  controlled by the top derivative alone,
  $`\|u\|_{W^{k,p}} \le \varepsilon \|D^{k+1} u\| + C \|u\|_{L^p}` for $`u \in W^{k+1,p}(\Omega)`.
* {forward}`TauCeti.Wkp.exists_norm_iteratedGradient_lowerOrder_le_of_isLipschitzDomain`: the
  interpolation inequality $`\|D^{k+1} u\| \le \varepsilon \|D^{k+2} u\| + C \|u\|_{L^p}` for
  $`u \in W^{k+2,p}(\Omega)`.
* {forward}`TauCeti.Wkp.exists_norm_le_of_norm_iteratedGradient_le_of_isLipschitzDomain`:
  absorption of the lower-order terms in an estimate of the top derivative.

## References

* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 7.28 (interpolation inequalities on domains) and the proof of Theorem 9.13.
* G. Ehrling, _On a type of eigenvalue problem for certain elliptic differential operators_,
  Math. Scand. *2* (1954), 267–285.
* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 5.2.
-/

public section

noncomputable section

namespace TauCeti

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Wkp

/-- *Ehrling's inequality on Lipschitz domains.* Let {lean}`Ω` be a bounded Lipschitz domain with an
additive Haar measure, $`1 \le p \le \infty` and $`j < k`. For every $`\varepsilon > 0` there is
$`C` with $`\|u\|_{W^{j,p}(\Omega)} \le \varepsilon \|u\|_{W^{k,p}(\Omega)} + C \|u\|_{L^p(\Omega)}`
for every $`u \in W^{k,p}(\Omega)`. -/
theorem exists_norm_toOrderL_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {j k : ℕ} (h : j < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : Wkp mu Ω p k, ‖toOrderL h.le u‖ ≤ ε * ‖u‖ + C * ‖value k u‖ :=
  exists_norm_toOrderL_le_of_isCompactOperator h.le
    (isCompactOperator_toOrderL_of_isLipschitzDomain hΩ hb h) hε

/-- *The lower-order part is controlled by the top derivative.* Let {lean}`Ω` be a bounded Lipschitz
domain with an additive Haar measure, and $`1 \le p \le \infty`. For every $`\varepsilon > 0` there
is $`C` with
$`\|u\|_{W^{k,p}(\Omega)} \le \varepsilon \|D^{k+1} u\|_{L^p(\Omega)} + C \|u\|_{L^p(\Omega)}` for
every $`u \in W^{k+1,p}(\Omega)`, where the left side is the norm of the lower-order part
$`\operatorname{lowerOrder}(k, u)`. -/
theorem exists_norm_lowerOrder_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : Wkp mu Ω p (k + 1),
      ‖lowerOrder k u‖ ≤ ε * ‖iteratedGradient k u‖ + C * ‖value (k + 1) u‖ :=
  exists_norm_lowerOrder_le_of_isCompactOperator
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb k) hε

/-- *The interpolation inequality on Lipschitz domains.* Let {lean}`Ω` be a bounded Lipschitz domain
with an additive Haar measure, and $`1 \le p \le \infty`. For every $`\varepsilon > 0` there is $`C`
with
$`\|D^{k+1} u\|_{L^p(\Omega)} \le \varepsilon \|D^{k+2} u\|_{L^p(\Omega)} + C \|u\|_{L^p(\Omega)}`
for every $`u \in W^{k+2,p}(\Omega)`. At $`k = 0` this is
$`\|\nabla u\| \le \varepsilon \|D^2u\| + C \|u\|`. -/
theorem exists_norm_iteratedGradient_lowerOrder_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : Wkp mu Ω p (k + 2),
      ‖iteratedGradient k (lowerOrder (k + 1) u)‖ ≤
        ε * ‖iteratedGradient (k + 1) u‖ + C * ‖value (k + 2) u‖ :=
  exists_norm_iteratedGradient_lowerOrder_le_of_isCompactOperator
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb (k + 1)) hε

/-- *Absorbing lower-order terms in a global estimate.* Let {lean}`Ω` be a bounded Lipschitz domain
with an additive Haar measure, and $`1 \le p \le \infty`. If the top derivative of every
$`u \in W^{k+1,p}(\Omega)` satisfies $`\|D^{k+1} u\| \le C (\|T u\| + \|u\|_{W^{k,p}})` for some map
{lean}`T` into a seminormed group, then there is $`D` with
$`\|u\|_{W^{k+1,p}} \le D (\|T u\| + \|u\|_{L^p})` for every $`u`. For a second-order operator
{lean}`T`, this removes the terms $`\|\nabla u\|` and $`\|u\|` of the $`W^{1,p}` norm from a global
estimate $`\|D^2u\| \le C (\|T u\| + \|\nabla u\| + \|u\|)`, keeping only $`\|u\|_{L^p}`. -/
theorem exists_norm_le_of_norm_iteratedGradient_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {k : ℕ}
    {G : Type*} [SeminormedAddCommGroup G] {T : Wkp mu Ω p (k + 1) → G} {C : ℝ}
    (hT : ∀ u, ‖iteratedGradient k u‖ ≤ C * (‖T u‖ + ‖lowerOrder k u‖)) :
    ∃ D, 0 ≤ D ∧ ∀ u, ‖u‖ ≤ D * (‖T u‖ + ‖value (k + 1) u‖) :=
  exists_norm_le_of_norm_iteratedGradient_le_of_isCompactOperator
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb k) hT

end Wkp

end TauCeti
