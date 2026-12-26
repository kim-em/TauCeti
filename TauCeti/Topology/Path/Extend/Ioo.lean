/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Path
public import TauCeti.Topology.Order.ExtendIoo
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import scripts.DocRoles

set_option doc.verso true

/-!
# The path traced by a function on an open interval

A curve is often produced not as a {name}`Path` but as a function $`g : \mathbb{R} \to X` defined on
an _open_ interval {forward_lean}`Set.Ioo (a : ℝ) b`, continuous there, and converging at each of
the two ends. This file turns such a function into an honest {name}`Path` between its two limits,
{forward}`Path.ofContinuousOnIoo`, and records what its values are on the interior of the unit
interval and what its range is.

The construction is the extension {forward_lean}`TauCeti.extendIoo (a : ℝ) b u v g` of $`g` across
the two ends of the interval by the prescribed values $`u` and $`v`
({module}`TauCeti.Topology.Order.ExtendIoo`), composed with the affine reparametrisation
{name}`AffineMap.lineMap` $`a` $`b` $`: [0, 1] \to [a, b]`. Because those two values are _given_
rather than recovered as limits, the continuity of the extension on
{forward_lean}`Set.Icc (a : ℝ) b` ({name}`TauCeti.continuousOn_Icc_extendIoo`) needs no separation
assumption on $`X`. Nothing else is needed: the two endpoint limits are exactly the data that a
{name}`Path` between them requires.

When $`X` is Hausdorff, the range is the {name}`closure`
$`\operatorname{closure}(g(\operatorname{Ioo}(a, b)))` rather than $`g(\operatorname{Ioo}(a, b))`:
the path traverses the closed interval, and the image of a compact set under a map continuous on it
is the closure of the image of the dense open part. So the closure of a curve given on an open
interval in a Hausdorff space is automatically path-connected, with the curve itself as the
interior of the traversal — which is what makes this construction useful, since the endpoints are
in general _not_ values of $`g`.

Whether the path is simple is not a matter of the extension but of $`g` and of the endpoints. The
one step of that argument which is not a plain composition is order-theoretic and lives in
{module -checked}`TauCeti.Order.Interval.Set.Injective`:
{name (scope := "TauCeti.Order.Interval.Set.Injective")}`TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo`
which a {name}`Path` specializes through its coercion, every point of {name}`unitInterval` lying
in $`\operatorname{Icc}(0, 1)`.

## Main declarations

* {forward}`Path.ofContinuousOnIoo` — the path traced by a function continuous on
  {forward_lean (ns := Set)}`Ioo (a : ℝ) b` with a limit at each end, from the limit at $`a` to
  the limit at $`b`.
* {forward}`Path.ofContinuousOnIoo_apply` and
  {forward}`Path.ofContinuousOnIoo_apply_of_mem_Ioo` — its values, in general and on the interior.
* {forward}`Path.range_ofContinuousOnIoo` — its range in a Hausdorff space is
  $`\operatorname{closure}(g(\operatorname{Ioo}(a, b)))`.

## Generality

The path is real, {name}`AffineMap.lineMap` and {name}`unitInterval` being so. The path and its
values ask nothing of $`X` beyond a topology; only the range computation is Hausdorff, the image of
a compact set having to be closed there.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Path

open TauCeti

variable {X : Type*} [TopologicalSpace X] {a b : ℝ} {u v : X} {g : ℝ → X}

/-- *The path traced by a function on an open interval.* If {lean}`g` is continuous on
{lean}`Ioo a b`, tends to {lean}`u` at {lean}`a` from the right and to {lean}`v` at {lean}`b` from
the left, then {lean}`g` traverses a path from {lean}`u` to {lean}`v`: the extension
{lean}`TauCeti.extendIoo a b u v g` of {lean}`g` across the two ends, read along the affine
parametrisation {name}`AffineMap.lineMap` {lean}`a` {lean}`b` of {lean}`Icc a b` by the unit
interval.

Its values on the interior of the unit interval are those of {lean}`g`
({forward}`Path.ofContinuousOnIoo_apply_of_mem_Ioo`) and, when {lean}`X` is Hausdorff, its range is
{lean}`closure (g '' Ioo a b)` ({forward}`Path.range_ofContinuousOnIoo`); the endpoints {lean}`u`
and {lean}`v` need not themselves be values of {lean}`g`. Compute with it through
{forward}`Path.ofContinuousOnIoo_apply` rather than through the definition. -/
noncomputable def ofContinuousOnIoo (hab : a < b) (hg : ContinuousOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v)) : Path u v where
  toFun t := extendIoo a b u v g (AffineMap.lineMap a b (t : ℝ))
  continuous_toFun :=
    (continuousOn_Icc_extendIoo hg hu hv).comp_continuous
      (by simp only [AffineMap.lineMap_apply_ring]; fun_prop)
      fun t => segment_eq_Icc hab.le ▸ lineMap_mem_segment ℝ a b t.property
  source' := by simp
  target' := by simp [hab]

/-- The path traced by {lean}`g` is the extension of {lean}`g` across the two ends of
{lean}`Ioo a b`, read along the affine parametrisation of {lean}`Icc a b` by the unit interval. -/
@[grind =]
theorem ofContinuousOnIoo_apply (hab : a < b) (hg : ContinuousOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v)) (t : I) :
    ofContinuousOnIoo hab hg hu hv t = extendIoo a b u v g (AffineMap.lineMap a b (t : ℝ)) :=
  -- Parenthesised: a bare `rfl` would demand that the body of `ofContinuousOnIoo` be exposed.
  (rfl)

/-- *On the interior of the unit interval the path traced by {lean}`g` is {lean}`g` itself*, along
the affine parametrisation. The endpoints are excluded because there the values of {lean}`g` are
unconstrained: they need not be the limits {lean}`u` and {lean}`v`, which is what makes the
construction more than a reparametrisation. -/
@[simp, grind =]
theorem ofContinuousOnIoo_apply_of_mem_Ioo (hab : a < b) (hg : ContinuousOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v)) {t : I}
    (ht : t ∈ Ioo (0 : I) 1) :
    ofContinuousOnIoo hab hg hu hv t = g (AffineMap.lineMap a b (t : ℝ)) := by
  rw [ofContinuousOnIoo_apply, extendIoo_apply_of_mem_Ioo]
  exact openSegment_eq_Ioo hab ▸ lineMap_mem_openSegment ℝ a b (by simpa using ht)

/-- *The range of the path traced by {lean}`g` in a Hausdorff space is the closure of the curve.* In
particular the closure of a curve in a Hausdorff space, defined on an open interval and converging
at both ends, is path-connected. -/
theorem range_ofContinuousOnIoo [T2Space X] (hab : a < b) (hg : ContinuousOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v)) :
    range (ofContinuousOnIoo hab hg hu hv) = closure (g '' Ioo a b) := by
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hparam : range (fun t : I => AffineMap.lineMap a b (t : ℝ)) = Icc a b := by
    rw [← image_eq_range, ← segment_eq_image_lineMap, segment_eq_Icc hab.le]
  have hcont : ContinuousOn (extendIoo a b u v g) (closure (Ioo a b)) :=
    hcl ▸ continuousOn_Icc_extendIoo hg hu hv
  have heq : EqOn (extendIoo a b u v g) g (Ioo a b) := fun _ hx => extendIoo_apply_of_mem_Ioo hx
  have hfun : ⇑(ofContinuousOnIoo hab hg hu hv)
      = extendIoo a b u v g ∘ fun t : I => AffineMap.lineMap a b (t : ℝ) :=
    funext (ofContinuousOnIoo_apply hab hg hu hv)
  rw [hfun, range_comp, hparam, ← hcl, image_closure_of_isCompact (hcl ▸ isCompact_Icc) hcont,
    heq.image_eq]

end Path
