/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.LinearAlgebra.Determinant.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivative lemmas on products

A function on a product $`E \times F` of the form
$`\varphi \circ \operatorname{fst} + \psi \circ \operatorname{snd}`, with $`\varphi : E \to G` and
$`\psi : F \to G`, is a _separated sum_: it depends on the two coordinates through two independent
functions. Its derivative at $`(a, b)` is the coproduct $`\operatorname{coprod}(\varphi', \psi')` of
the derivatives of the two summands, so it vanishes exactly when both summands have vanishing
derivative. This is the first-order input for the study of critical points of separated sums, for
instance of Morse functions on a product manifold.

The derivative of a graph map $`(x, y) \mapsto (x, u (x, y))` can likewise be reconstructed from the
derivatives of its two coordinate slices. When the vertical slice has identity derivative, the
result is the canonical linear graph shear.

For a function of a scalar first variable, the partial derivatives along the coordinate lines
$`s \mapsto (s, b)` and $`t \mapsto (a, t)` are its derivative applied to $`(1, 0)` and $`(0, 1)`.
The same holds one order higher for the first derivative, and more generally along any line
$`r \mapsto p + r \cdot q`. When the first variable lies in $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{k} = \mathbb{C}`, a function differentiable everywhere whose partial derivative in the
first variable vanishes everywhere is constant along every horizontal line. For a function
differentiable at every point of a union $`\mathbb{k} \times T` of horizontal lines, the partial
derivative vanishes on $`\mathbb{k} \times T` exactly when the function is constant along each of
these lines.

The derivative of the reflected map $`(s, t) \mapsto u(-s, t)` is the derivative of $`u` at the
reflected point precomposed with the reflection {name}`LinearIsometryEquiv.negFst`
({forward}`TauCeti.fderiv_comp_neg_fst`); in particular the reflection negates the derivative along
the first factor and keeps the one along the second, and it keeps the distance of the derivative to
the derivative $`(s, t) \mapsto t \cdot v` of a map constant along the first factor
({forward}`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`).

The product $`\eta(t) \cdot u(t, x)` of a function of the first variable alone and a function on the
product, with values in a normed commutative algebra, has the expected derivative, with a norm bound
in terms of bounds on the factors and their derivatives ({forward}`TauCeti.hasFDerivAt_mul_fst`,
{forward}`TauCeti.norm_fderiv_mul_fst_le`).

In the same algebra setting, the map $`(y, w) \mapsto (y, f(y) \cdot w)`, which rescales the fibre
over $`y` by $`f(y)`, has derivative $`(u, n) \mapsto (u, f(z) \cdot n + w \cdot Df(z)(u))` at
$`(z, w)` ({forward}`TauCeti.hasFDerivAt_prodMk_fst_mul_snd`,
{forward}`TauCeti.fderiv_prodMk_fst_mul_snd`).

A function vanishing on the zero section $`E \times \{0\}` near $`(x, 0)` and strictly
differentiable there is its derivative applied to the normal coordinate, up to an error $`o(\|w\|)`
as $`(z, w) \to (x, 0)` ({forward}`HasStrictFDerivAt.isLittleO_sub_apply_inr`). This is how a
function vanishing along a submanifold is compared with the normal coordinate of a chart flattening
it.

## Main declarations

* {forward}`HasFDerivAt.comp_fst_add_comp_snd`: the derivative of a separated sum is the coproduct
  of the derivatives of its summands.
* {forward}`TauCeti.hasDerivAt_prodMk_left`, {forward}`TauCeti.hasDerivAt_prodMk_right`: the
  coordinate lines through a point have velocities $`(1, 0)` and $`(0, 1)`.
* {forward}`TauCeti.hasDerivAt_fderiv_apply_fst`, {forward}`TauCeti.hasDerivAt_fderiv_apply_snd`:
  the partial derivatives of a first partial derivative.
* {forward}`TauCeti.hasDerivAt_fderiv_apply_line`: the derivative of a first derivative along a
  line.
* {forward}`TauCeti.apply_eq_apply_zero_of_fderiv_fst_eq_zero`: a differentiable function with
  vanishing partial derivative in its first variable, in $`\mathbb{R}` or $`\mathbb{C}`, is constant
  along horizontal lines.
* {forward}`TauCeti.eq_zero_of_fderiv_fst_eq_zero_of_tendsto`: such a function which tends to $`0`
  along a nontrivial filter, for instance as $`s \to +\infty`, on each horizontal line vanishes.
* {forward}`TauCeti.fderiv_fst_eqOn_zero_iff`: for a function differentiable at every point of
  $`\mathbb{k} \times T`, with $`\mathbb{k} = \mathbb{R}` or $`\mathbb{k} = \mathbb{C}`, the partial
  derivative in the first variable vanishes on $`\mathbb{k} \times T` exactly when the function is
  constant along the horizontal lines through $`T`.
* {forward}`TauCeti.fderiv_comp_fst_add_comp_snd`: the same for the totalized derivative.
* {forward}`TauCeti.range_fderiv_prodMk_const`,
  {forward}`TauCeti.mem_range_fderiv_prodMk_const_iff`: the range of the derivative of
  $`w \mapsto (w, c)` is the kernel of the second projection.
* {forward}`TauCeti.surjective_fderiv_prodMap`: a product {forward_lean}`Prod.map f g` of maps with
  surjective derivatives has surjective derivative;
  {forward}`TauCeti.surjective_fderiv_prodMap_of_differentiableOn` is the same on a product
  {forward_lean}`s ×ˢ t` of open sets.
* {forward}`TauCeti.fderiv_comp_fst_add_comp_snd_eq_zero_iff`: a separated sum of differentiable
  functions is critical at $`(a, b)` exactly when both summands are critical at $`a` and $`b`.
* {forward}`DifferentiableAt.hasFDerivAt_slice_fst`,
  {forward}`DifferentiableAt.hasFDerivAt_slice_snd`: the derivatives of the slices
  $`y \mapsto g (y, t)` and $`t \mapsto g (y, t)` of a map differentiable at the point $`(y, t)`.
* {forward}`TauCeti.fderiv_slice_left`, {forward}`TauCeti.fderiv_slice_right`: the derivatives of
  the two slices of a function on a product are the restrictions of its derivative.
* {forward}`TauCeti.hasFDerivAt_fderiv_slice_right`: the second-variable slice derivatives of a
  $`C^2` function have as derivative its second derivative with the second argument restricted to
  the second factor.
* {forward}`DifferentiableAt.isInvertible_fderiv_comp_inr_iff`: for a differentiable scalar-target
  map, invertibility of the right partial Fréchet derivative is equivalent to nonvanishing of the
  slice derivative.
* {forward}`TauCeti.differentiableAt_comp_snd_iff` and {forward}`TauCeti.fderiv_comp_snd`: a
  function of the second variable alone is differentiable exactly when the function is, and its
  derivative is the derivative of the function read on the second component, with no
  differentiability assumption.
* {forward}`TauCeti.fderiv_comp_snd_apply_mk_zero`: a function of the second variable alone has zero
  derivative along the first factor.
* {forward}`TauCeti.norm_fderiv_comp_snd_le`: the derivative of a function of the second variable
  alone has norm at most that of the derivative of the function.
* {forward}`TauCeti.fderiv_comp_fst`, {forward}`TauCeti.norm_fderiv_comp_fst_le`: the derivative of
  a function of the first variable alone, and the bound of its norm by that of the derivative of the
  function.
* {forward}`TauCeti.fderiv_add_comp_fst`: the derivative of $`y \mapsto f(y) + h(y_1)`, a function
  on the product plus a function of the first variable alone.
* {forward}`TauCeti.fderiv_comp_add_snd`: translating in the second coordinate commutes with taking
  the derivative.
* {forward}`TauCeti.fderiv_const_prodMk`: a map with a constant first coordinate has the derivative
  of its second coordinate, with no differentiability assumption.
* {forward}`TauCeti.fderiv_apply_fst`: the first coordinate of the derivative of a map into a
  product is the derivative of its first coordinate.
* {forward}`TauCeti.fderivWithin_fst_apply`, {forward}`TauCeti.fderivWithin_snd_apply`: the
  derivative within a set of a coordinate of a map into a product is that coordinate of its
  derivative within the set.
* {forward}`TauCeti.fderiv_apply_of_fst_eventuallyEq`: a map of products preserving the first
  coordinate near a point has derivative $`v \mapsto (v_1, D(v))`, with $`D` the derivative of its
  second coordinate.
* {forward}`HasDerivAt.hasFDerivAt_comp_snd`: a function $`p \mapsto x(p_2)` of a scalar second
  variable alone has derivative $`(\sigma, \tau) \mapsto \tau \cdot x'`.
* {forward}`HasDerivAt.hasFDerivAt_comp_fst_sub_comp_snd`: the map $`p \mapsto u_1(p_1) - u_2(p_2)`
  of two scalar variables has derivative $`(s, t) \mapsto s \cdot a - t \cdot b`.
* {forward}`TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right`: the derivative of a
  function on a product is the sum of the derivatives of its two slices.
* {forward}`DifferentiableAt.fderiv_apply_mk_zero`,
  {forward}`DifferentiableAt.fderiv_apply_zero_mk`: evaluating the derivative of a function on a
  product at $`(v, 0)` or $`(0, w)` gives the slice derivative.
* {forward}`TauCeti.fderiv_uncurry_apply`: the derivative of $`(s, y) \mapsto f s y` for a family
  with a scalar parameter, in terms of {name}`deriv` in the parameter and the derivative of $`f(s)`.
* {forward}`TauCeti.hasDerivAt_slice_left`, {forward}`TauCeti.hasDerivAt_slice_right`: the partial
  derivatives of a function in a scalar first or second variable are its derivative applied to
  $`(1, 0)` and $`(0, 1)`.
* {forward}`TauCeti.eventually_deriv_eq_fderiv_slice`: near $`a`, the partial derivative in a scalar
  second variable of a family that is $`C^1` at $`(a, t)` is the derivative of the uncurried family
  applied to $`(0, 1)`.
* {forward}`TauCeti.hasDerivAt_slice_right_left`, {forward}`TauCeti.hasDerivAt_slice_right_right`:
  the partial derivatives of a function on a triple product in a scalar middle or last variable are
  its derivative applied to $`(0, 1, 0)` and $`(0, 0, 1)`.
* {forward}`TauCeti.hasDerivAt_fst_slice_left`, {forward}`TauCeti.hasDerivAt_snd_slice_left`,
  {forward}`TauCeti.hasDerivAt_fst_slice_right`, {forward}`TauCeti.hasDerivAt_snd_slice_right`: the
  same for the two components of a map into a product.
* {forward}`TauCeti.strictMonoOn_fst_slice_of_pos`,
  {forward}`TauCeti.strictAntiOn_fst_slice_of_neg`: a vertical slice $`t \mapsto X(x, t)` of a map
  $`(X, Y) : E \times \mathbb{R} \to \mathbb{R} \times H` is strictly monotone (antitone) on an
  interval where $`\partial_y X` is positive (negative).
* {forward}`TauCeti.fderiv_apply_one_zero_fst_mul_fderiv_apply_zero_one_snd_eq_det`: at a point of a
  line $`y = c` that a map of the plane sends into a horizontal line, $`X_x Y_y` is its Jacobian
  determinant.
* {forward}`TauCeti.norm_deriv_slice_right_le`: the partial derivative in a scalar second variable
  has norm at most that of the derivative.
* {forward}`ContDiffOn.continuousOn_deriv_slice_right`: the partial derivative in a scalar second
  variable of a $`C^1` map is continuous along every vertical segment inside its open domain.
* {forward}`TauCeti.continuous_deriv_slice_right_graph`: the partial derivative in a scalar second
  variable of a map that is $`C^1` along a continuous graph $`a \mapsto (a, \varphi a)` is
  continuous along it.
* {forward}`TauCeti.continuous_fderiv_apply_slice_right`: for a $`C^1` map, $`t \mapsto df(a, t) v`
  is continuous.
* {forward}`TauCeti.continuous_fderiv_slice_right`: the derivative of the second-variable slices of
  a $`C^1` function of two variables is continuous in both variables.
* {forward}`TauCeti.tsupport_fderiv_slice_right_subset`: the derivatives of the second-variable
  slices are supported in the topological support of the function.
* {forward}`TauCeti.tsupport_deriv_slice_fst_subset`: a common closed support for nearby slices
  also supports the derivative in the scalar first variable.
* {forward}`TauCeti.fderiv_apply_mk_one_zero`: the derivative of a function in a scalar first
  variable, applied to $`(1, 0)`, is the derivative of its first-variable slice.
* {forward}`TauCeti.fderiv_apply_one_zero_of_forall_apply_mk_eq`,
  {forward}`TauCeti.fderiv_apply_zero_one_of_forall_apply_mk_eq`: a map fixing a horizontal line or
  a vertical segment pointwise has derivative fixing its direction along it.
* {forward}`TauCeti.fderiv_eq_id_of_forall_apply_mk_eq`: a map of the plane fixing a horizontal line
  and a vertical segment through a point is tangent to the identity there.
* {forward}`HasFDerivAt.comp_graph`, {forward}`TauCeti.fderiv_comp_graph_apply`: the chain rule
  along a graph $`x \mapsto f(x, u(x))`.
* {forward}`HasFDerivAt.superposition`: the chain rule for a superposition $`x \mapsto A(x)(u(x))`
  in terms of the partial derivatives of $`A`.
* {forward}`TauCeti.fderiv_comp_snd_prodMk`: the chain rule along a graph $`w \mapsto f(w_2, u(w))`
  over the second factor of a product.
* {forward}`TauCeti.norm_fderiv_comp_graph_le`: the derivative along a graph has norm at most
  $`\|Df\| \max(1, \|Du\|)`.
* {forward}`TauCeti.exists_bound_norm_fderiv_comp_graph`: along maps with values in a compact set
  and uniformly bounded derivatives, the derivatives of $`x \mapsto f(x, u_i(x))` are uniformly
  bounded.
* {forward}`TauCeti.fderiv_lineMap_apply`, {forward}`TauCeti.fderiv_lineMap_apply_zero_one`,
  {forward}`TauCeti.norm_fderiv_lineMap_comp_inl_le`: the derivative of the straight-line homotopy
  $`(x, t) \mapsto` {name}`AffineMap.lineMap` $`(f(x), g(x), t)`, its time derivative
  $`g(x) - f(x)`, and the bound of its spatial derivative by common bounds for $`Df` and $`Dg`.
* {forward}`HasFDerivAt.fderiv_comp_graph_eq_fderiv_slice_of_fderiv_right_eq_zero`: along a
  differentiable graph through a spatial critical point, only the parameter derivative contributes.
* {forward}`HasFDerivAt.comp_graph_of_fderiv_right_eq_zero`: a derivative witness along such a graph
  is the restriction of the ambient derivative to the first factor.
* {forward}`DifferentiableAt.hasFDerivAt_fst_prodMk_of_slices`: the derivative of a graph map from
  its horizontal derivative and its vertical identity derivative.
* {forward}`TauCeti.fderiv_comp_neg_fst`, {forward}`TauCeti.fderiv_comp_neg_fst_apply_mk_zero`,
  {forward}`TauCeti.fderiv_comp_neg_fst_apply_zero_mk`: the derivative of the reflected map
  $`(s, t) \mapsto u(-s, t)` and its derivatives along the two factors.
* {forward}`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`: the reflection keeps the distance
  of the derivative to that of a map constant along the first factor.
* {forward}`TauCeti.hasFDerivAt_prodMk_fst_mul_snd`, {forward}`TauCeti.fderiv_prodMk_fst_mul_snd`:
  the derivative of the fibre rescaling $`(y, w) \mapsto (y, f(y) \cdot w)`.
* {forward}`TauCeti.fderiv_clm_apply_comp_inr`: the derivative of $`(z, v) \mapsto g z v` along the
  second factor is $`g(x)`.
* {forward}`HasFDerivAt.clm_comp_fst_apply`, {forward}`HasStrictFDerivAt.clm_comp_fst_apply`: the
  derivative of $`v \mapsto \pi(v_1)(S(v))` for a family $`\pi` of continuous linear maps depending
  on the first variable.
* {forward}`HasStrictFDerivAt.isLittleO_sub_apply_inr`: a function vanishing on the zero section is,
  to first order at a point of it, its normal derivative applied to the normal coordinate.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {φ : E → G} {ψ : F → G} {φ' : E →L[𝕜] G} {ψ' : F →L[𝕜] G} {a : E} {b : F}

/-- The derivative of a separated sum {lean}`φ ∘ Prod.fst + ψ ∘ Prod.snd` at $`(a, b)` is the
coproduct of the derivatives of {lean}`φ` at {lean}`a` and of {lean}`ψ` at {lean}`b`. -/
theorem _root_.HasFDerivAt.comp_fst_add_comp_snd (hφ : HasFDerivAt φ φ' a)
    (hψ : HasFDerivAt ψ ψ' b) :
    HasFDerivAt (φ ∘ Prod.fst + ψ ∘ Prod.snd) (φ'.coprod ψ') (a, b) := by
  have h := (hφ.comp (a, b) (hasFDerivAt_fst (𝕜 := 𝕜) (p := (a, b)))).add
    (hψ.comp (a, b) (hasFDerivAt_snd (𝕜 := 𝕜) (p := (a, b))))
  rwa [ContinuousLinearMap.comp_fst_add_comp_snd] at h

/-- The totalized derivative of a separated sum of differentiable functions is the coproduct of
the derivatives of its summands. -/
@[simp]
theorem fderiv_comp_fst_add_comp_snd (hφ : DifferentiableAt 𝕜 φ a) (hψ : DifferentiableAt 𝕜 ψ b) :
    fderiv 𝕜 (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) = (fderiv 𝕜 φ a).coprod (fderiv 𝕜 ψ b) :=
  (hφ.hasFDerivAt.comp_fst_add_comp_snd hψ.hasFDerivAt).fderiv

/-- A separated sum of differentiable functions is critical at $`(a, b)` exactly when both summands
are critical at {lean}`a` and at {lean}`b`. This is not a {tactic}`simp` lemma: the {attr}`@[simp]`
lemma {name}`TauCeti.fderiv_comp_fst_add_comp_snd` already rewrites its left-hand side to
{lean}`(fderiv 𝕜 φ a).coprod (fderiv 𝕜 ψ b) = 0`. -/
theorem fderiv_comp_fst_add_comp_snd_eq_zero_iff (hφ : DifferentiableAt 𝕜 φ a)
    (hψ : DifferentiableAt 𝕜 ψ b) :
    fderiv 𝕜 (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) = 0 ↔
      fderiv 𝕜 φ a = 0 ∧ fderiv 𝕜 ψ b = 0 := by
  rw [fderiv_comp_fst_add_comp_snd hφ hψ]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext v
      simpa using congrArg (fun L : E × F →L[𝕜] G ↦ L (v, 0)) h
    · ext w
      simpa using congrArg (fun L : E × F →L[𝕜] G ↦ L (0, w)) h
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
    ext <;> simp

/-- Evaluating the derivative of a function on a product at $`(v, 0)` gives the derivative of its
first-variable slice at {lean}`v`. -/
theorem _root_.DifferentiableAt.fderiv_apply_mk_zero {f : E × F → G}
    (hf : DifferentiableAt 𝕜 f (a, b)) (v : E) :
    fderiv 𝕜 f (a, b) (v, 0) = fderiv 𝕜 (fun x ↦ f (x, b)) a v :=
  (congrArg (· v) (hf.hasFDerivAt.comp a (hasFDerivAt_prodMk_left a b)).fderiv).symm

/-- Evaluating the derivative of a function on a product at $`(0, w)` gives the derivative of its
second-variable slice at {lean}`w`. -/
theorem _root_.DifferentiableAt.fderiv_apply_zero_mk {f : E × F → G}
    (hf : DifferentiableAt 𝕜 f (a, b)) (w : F) :
    fderiv 𝕜 f (a, b) (0, w) = fderiv 𝕜 (fun y ↦ f (a, y)) b w :=
  (congrArg (· w) (hf.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv).symm

/-- The derivative of the first-variable slice {lean}`fun x ↦ f (x, b)` is the derivative of
{lean}`f` restricted to the first factor. -/
theorem fderiv_slice_left {f : E × F → G} (hf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 (fun x ↦ f (x, b)) a = (fderiv 𝕜 f (a, b)).comp (ContinuousLinearMap.inl 𝕜 E F) :=
  (hf.hasFDerivAt.comp a (hasFDerivAt_prodMk_left a b)).fderiv

/-- The derivative of the second-variable slice {lean}`fun y ↦ f (a, y)` is the derivative of
{lean}`f` restricted to the second factor. -/
theorem fderiv_slice_right {f : E × F → G} (hf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 (fun y ↦ f (a, y)) b = (fderiv 𝕜 f (a, b)).comp (ContinuousLinearMap.inr 𝕜 E F) :=
  (hf.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv

/-- The second-variable slice derivatives $`w \mapsto D(y \mapsto f(w_1, y))(w_2)` of a map $`C^2`
at {lean}`z` are differentiable at {lean}`z`, with derivative the second derivative of {lean}`f` at
{lean}`z` with its second argument restricted to the second factor. -/
theorem hasFDerivAt_fderiv_slice_right {f : E × F → G} {z : E × F} (hf : ContDiffAt 𝕜 2 f z) :
    HasFDerivAt (fun w : E × F ↦ fderiv 𝕜 (fun y ↦ f (w.1, y)) w.2)
      (((ContinuousLinearMap.compL 𝕜 F (E × F) G).flip (ContinuousLinearMap.inr 𝕜 E F)).comp
        (fderiv 𝕜 (fderiv 𝕜 f) z)) z := by
  set L := (ContinuousLinearMap.compL 𝕜 F (E × F) G).flip (ContinuousLinearMap.inr 𝕜 E F)
  -- Near `z`, the slice derivative is `L` applied to the derivative of `f`.
  have heq : (fun w ↦ L (fderiv 𝕜 f w)) =ᶠ[nhds z]
      fun w : E × F ↦ fderiv 𝕜 (fun y ↦ f (w.1, y)) w.2 := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact (fderiv_slice_right (hw.differentiableAt (by norm_num))).symm
  exact (L.hasFDerivAt.comp z ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt).congr_of_eventuallyEq heq.symm

/-- For a differentiable scalar-target map $`f : E \times \mathbb{k} \to \mathbb{k}`, the right
Fréchet partial derivative {lean}`fderiv 𝕜 f u ∘L .inr 𝕜 E 𝕜` is invertible if and only if the slice
derivative {lean}`deriv (fun t ↦ f (u.1, t)) u.2` is nonzero. -/
theorem _root_.DifferentiableAt.isInvertible_fderiv_comp_inr_iff {f : E × 𝕜 → 𝕜} {u : E × 𝕜}
    (hf : DifferentiableAt 𝕜 f u) :
    (fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E 𝕜).IsInvertible ↔
      deriv (fun t ↦ f (u.1, t)) u.2 ≠ 0 := by
  rw [← fderiv_slice_right hf, ← toSpanSingleton_deriv,
    ContinuousLinearMap.isInvertible_toSpanSingleton_iff]

/-- The derivative of a function on a product is the sum of the derivatives of its two slices,
applied to the two components of the direction. -/
theorem fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right {f : E × F → G}
    (hf : DifferentiableAt 𝕜 f (a, b)) (w : E × F) :
    fderiv 𝕜 f (a, b) w =
      fderiv 𝕜 (fun x ↦ f (x, b)) a w.1 + fderiv 𝕜 (fun y ↦ f (a, y)) b w.2 := by
  rw [fderiv_slice_left hf, fderiv_slice_right hf]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

open scoped Topology in
/-- A differentiable function on a product has zero derivative at a point if both coordinate
slices through that point are constant near it. -/
theorem _root_.DifferentiableAt.hasFDerivAt_zero_of_const_slices {f : E × F → G} {c : G}
    (hf : DifferentiableAt 𝕜 f (a, b)) (h₁ : ∀ᶠ x in 𝓝 a, f (x, b) = c)
    (h₂ : ∀ᶠ y in 𝓝 b, f (a, y) = c) :
    HasFDerivAt f (0 : E × F →L[𝕜] G) (a, b) := by
  have h : fderiv 𝕜 f (a, b) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf,
      Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ c) h₁,
      Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ c) h₂]
    simp
  exact h ▸ hf.hasFDerivAt

/-- The derivative of $`(s, y) \mapsto f s y`, for a family {lean}`f` with a scalar parameter, sends
$`(\tau, \xi)` to $`\tau \cdot \partial_s f + D(f(s))(\xi)`: the parameter slice contributes through
its derivative {name}`deriv`. -/
theorem fderiv_uncurry_apply {f : 𝕜 → F → G} {p : 𝕜 × F}
    (hf : DifferentiableAt 𝕜 (Function.uncurry f) p) (w : 𝕜 × F) :
    fderiv 𝕜 (Function.uncurry f) p w =
      w.1 • deriv (fun r ↦ f r p.2) p.1 + fderiv 𝕜 (f p.1) p.2 w.2 := by
  obtain ⟨s, y⟩ := p
  rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf]
  simp only [Function.uncurry_apply_pair, fderiv_eq_smul_deriv]

/-- A function of the second variable alone is differentiable at {lean}`z` exactly when the function
is differentiable at {lean}`z.2`. -/
theorem differentiableAt_comp_snd_iff {f : F → G} {z : E × F} :
    DifferentiableAt 𝕜 (f ∘ Prod.snd) z ↔ DifferentiableAt 𝕜 f z.2 := by
  obtain ⟨a, b⟩ := z
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp _ differentiableAt_snd⟩
  -- Restricted to the slice `y ↦ (a, y)`, the function `f ∘ Prod.snd` is `f` itself.
  simpa [Function.comp_def] using h.comp b (hasFDerivAt_prodMk_right (𝕜 := 𝕜) a b).differentiableAt

/-- The derivative of a function of the second variable alone is the derivative of the function
read on the second component. No differentiability is needed: otherwise both sides are zero. -/
theorem fderiv_comp_snd (f : F → G) (z : E × F) :
    fderiv 𝕜 (f ∘ Prod.snd) z = (fderiv 𝕜 f z.2).comp (ContinuousLinearMap.snd 𝕜 E F) :=
  (ContinuousLinearMap.snd 𝕜 E F).fderiv_comp_right_of_rightInverse
    (ContinuousLinearMap.inr 𝕜 E F) (fun _ ↦ by simp) f z

/-- A function of the second variable alone has zero derivative along the first factor. No
differentiability is needed: otherwise the derivative is zero. -/
theorem fderiv_comp_snd_apply_mk_zero (f : F → G) (z : E × F) (v : E) :
    fderiv 𝕜 (fun w : E × F ↦ f w.2) z (v, 0) = 0 := by
  simp [← Function.comp_def f Prod.snd, fderiv_comp_snd]

/-- The derivative of a function of the second variable alone has norm at most that of the
derivative of the function: {lean}`‖fderiv 𝕜 (fun w ↦ f w.2) z‖ ≤ ‖fderiv 𝕜 f z.2‖`. -/
theorem norm_fderiv_comp_snd_le (f : F → G) (z : E × F) :
    ‖fderiv 𝕜 (fun w : E × F ↦ f w.2) z‖ ≤ ‖fderiv 𝕜 f z.2‖ := by
  rw [← Function.comp_def f Prod.snd, fderiv_comp_snd]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le 𝕜 E F))

/-- A function of the first variable alone has derivative $`Df \circ \operatorname{fst}`. No
differentiability is needed: otherwise both sides are zero. -/
@[simp]
theorem fderiv_comp_fst (f : E → G) (z : E × F) :
    fderiv 𝕜 (fun w : E × F ↦ f w.1) z = (fderiv 𝕜 f z.1).comp (ContinuousLinearMap.fst 𝕜 E F) :=
  (ContinuousLinearMap.fst 𝕜 E F).fderiv_comp_right_of_rightInverse
    (ContinuousLinearMap.inl 𝕜 E F) (fun _ ↦ by simp) f z

/-- The derivative of a function of the first variable alone has norm at most that of the
derivative of the function: {lean}`‖fderiv 𝕜 (fun w ↦ f w.1) z‖ ≤ ‖fderiv 𝕜 f z.1‖`. -/
theorem norm_fderiv_comp_fst_le (f : E → G) (z : E × F) :
    ‖fderiv 𝕜 (fun w : E × F ↦ f w.1) z‖ ≤ ‖fderiv 𝕜 f z.1‖ := by
  rw [fderiv_comp_fst]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le 𝕜 E F))

/-- The derivative of $`y \mapsto f(y) + h(y_1)`, a function on the product plus a function of the
first variable alone, is that of {lean}`f` plus that of {lean}`h` read on the first component. -/
theorem fderiv_add_comp_fst {f : E × F → G} {h : E → G} {z : E × F}
    (hf : DifferentiableAt 𝕜 f z) (hh : DifferentiableAt 𝕜 h z.1) :
    fderiv 𝕜 (fun y ↦ f y + h y.1) z =
      fderiv 𝕜 f z + (fderiv 𝕜 h z.1).comp (ContinuousLinearMap.fst 𝕜 E F) :=
  (hf.hasFDerivAt.add (hh.hasFDerivAt.comp z hasFDerivAt_fst)).fderiv

/-- The derivative of the translate {lean}`fun w : E × F ↦ f (w.1, w.2 + c)` at {lean}`z` is that of
{lean}`f` at {lean}`(z.1, z.2 + c)`. No differentiability is needed: otherwise both sides are zero.
-/
theorem fderiv_comp_add_snd {f : E × F → G} (c : F) (z : E × F) :
    fderiv 𝕜 (fun w : E × F ↦ f (w.1, w.2 + c)) z = fderiv 𝕜 f (z.1, z.2 + c) := by
  have htr : (fun w : E × F ↦ f (w.1, w.2 + c)) = fun w ↦ f (w + ((0 : E), c)) := by
    funext ⟨a, b⟩
    simp
  rw [htr, fderiv_comp_add_right]
  congr 1
  ext <;> simp

/-- A map $`w \mapsto (c, g w)` with a constant first coordinate has the derivative of {lean}`g` in
the second coordinate, with no differentiability assumption. -/
theorem fderiv_const_prodMk (c : F) (g : E → G) (x : E) :
    fderiv 𝕜 (fun w ↦ (c, g w)) x = (ContinuousLinearMap.inr 𝕜 F G).comp (fderiv 𝕜 g x) := by
  have h : (fun w ↦ (c, g w)) = fun w ↦ (c, 0) + (ContinuousLinearMap.inr 𝕜 F G ∘ g) w := by
    ext w <;> simp
  rw [h, fderiv_const_add, (ContinuousLinearMap.inr 𝕜 F G).fderiv_comp_left_of_leftInverse
    (ContinuousLinearMap.snd 𝕜 F G) (fun _ ↦ rfl)]

/-- The range of the derivative of $`w \mapsto (w, c)` is the kernel of the second projection. -/
theorem range_fderiv_prodMk_const (c : F) (x : E) :
    (fderiv 𝕜 (fun w ↦ (w, c)) x).toLinearMap.range = LinearMap.ker (LinearMap.snd 𝕜 E F) := by
  rw [(hasFDerivAt_prodMk_left x c).fderiv, ContinuousLinearMap.coe_inl, LinearMap.range_inl,
    LinearMap.ker_snd]

/-- A vector lies in the range of the derivative of $`w \mapsto (w, c)` exactly when its second
component vanishes. -/
theorem mem_range_fderiv_prodMk_const_iff (c : F) (x : E) (v : E × F) :
    v ∈ (fderiv 𝕜 (fun w ↦ (w, c)) x).toLinearMap.range ↔ v.2 = 0 := by
  rw [range_fderiv_prodMk_const, LinearMap.mem_ker, LinearMap.snd_apply]

/-- The derivative of a product map {lean}`Prod.map f g` at {lean}`p` is surjective when {lean}`f`
and {lean}`g` are differentiable at {lean}`p.1` and {lean}`p.2` with surjective derivatives there.
-/
theorem surjective_fderiv_prodMap {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {f : E → G} {g : F → H} {p : E × F} (hf : DifferentiableAt 𝕜 f p.1)
    (hg : DifferentiableAt 𝕜 g p.2) (hf' : Function.Surjective (fderiv 𝕜 f p.1))
    (hg' : Function.Surjective (fderiv 𝕜 g p.2)) :
    Function.Surjective (fderiv 𝕜 (Prod.map f g) p) := by
  rw [(hf.hasFDerivAt.prodMap p hg.hasFDerivAt).fderiv, ContinuousLinearMap.coe_prodMap']
  exact hf'.prodMap hg'

/-- The derivative of a product map {lean}`Prod.map f g` is surjective at every point of
{lean}`s ×ˢ t` when {lean}`f` and {lean}`g` are differentiable on the open sets {lean}`s` and
{lean}`t` with surjective derivatives there: a product of submersions is a submersion. -/
theorem surjective_fderiv_prodMap_of_differentiableOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] {f : E → G} {g : F → H} {s : Set E} {t : Set F} (hs : IsOpen s)
    (ht : IsOpen t) (hf : DifferentiableOn 𝕜 f s) (hg : DifferentiableOn 𝕜 g t)
    (hf' : ∀ x ∈ s, Function.Surjective (fderiv 𝕜 f x))
    (hg' : ∀ y ∈ t, Function.Surjective (fderiv 𝕜 g y)) :
    ∀ p ∈ s ×ˢ t, Function.Surjective (fderiv 𝕜 (Prod.map f g) p) := fun _ hp ↦
  surjective_fderiv_prodMap (hf.differentiableAt (hs.mem_nhds hp.1))
    (hg.differentiableAt (ht.mem_nhds hp.2)) (hf' _ hp.1) (hg' _ hp.2)

/-- The first coordinate of the derivative of a map $`f : E \to F \times G` is the derivative of its
first coordinate {lean}`fun x ↦ (f x).1`. -/
theorem fderiv_apply_fst {f : E → F × G} {L : E →L[𝕜] F} (hf : DifferentiableAt 𝕜 f a)
    (hL : HasFDerivAt (fun x ↦ (f x).1) L a) (v : E) : (fderiv 𝕜 f a v).1 = L v := by
  simp [← hL.fderiv, fderiv.fst hf]

/-- The derivative within {lean}`s` of the first coordinate {lean}`fun x ↦ (f x).1` of a map
$`f : E \to F \times G` is the first coordinate of the derivative of {lean}`f` within {lean}`s`. -/
theorem fderivWithin_fst_apply {f : E → F × G} {s : Set E} (hs : UniqueDiffWithinAt 𝕜 s a)
    (hf : DifferentiableWithinAt 𝕜 f s a) (v : E) :
    fderivWithin 𝕜 (fun x ↦ (f x).1) s a v = (fderivWithin 𝕜 f s a v).1 := by
  simp [fderivWithin.fst hs hf]

/-- The derivative within {lean}`s` of the second coordinate {lean}`fun x ↦ (f x).2` of a map
$`f : E \to F \times G` is the second coordinate of the derivative of {lean}`f` within {lean}`s`. -/
theorem fderivWithin_snd_apply {f : E → F × G} {s : Set E} (hs : UniqueDiffWithinAt 𝕜 s a)
    (hf : DifferentiableWithinAt 𝕜 f s a) (v : E) :
    fderivWithin 𝕜 (fun x ↦ (f x).2) s a v = (fderivWithin 𝕜 f s a v).2 := by
  simp [fderivWithin.snd hs hf]

/-- The derivative of a map of products that preserves the first coordinate near {lean}`x` preserves
that coordinate. Its second component is the derivative of the second coordinate function. -/
theorem fderiv_apply_of_fst_eventuallyEq {f : E × F → E × G} {x : E × F}
    (hf : (fun q ↦ (f q).1) =ᶠ[nhds x] Prod.fst) (hd : DifferentiableAt 𝕜 f x) (v : E × F) :
    fderiv 𝕜 f x v = (v.1, fderiv 𝕜 (fun q ↦ (f q).2) x v) := by
  have hD := hf.fderiv_eq (𝕜 := 𝕜)
  rw [fderiv.fst hd, fderiv_fst] at hD
  refine Prod.ext ?_ ?_
  · simpa using DFunLike.congr_fun hD v
  · simp [fderiv.snd hd]

/-- A function $`p \mapsto x(p_2)` of a scalar second variable alone, where {lean}`x` has derivative
{lean}`x'` at {lean}`z.2`, has derivative $`(\sigma, \tau) \mapsto \tau \cdot x'` at {lean}`z`. -/
theorem _root_.HasDerivAt.hasFDerivAt_comp_snd {x : 𝕜 → G} {x' : G} {z : E × 𝕜}
    (hx : HasDerivAt x x' z.2) :
    HasFDerivAt (fun p : E × 𝕜 ↦ x p.2) ((ContinuousLinearMap.snd 𝕜 E 𝕜).smulRight x') z := by
  refine (hx.hasFDerivAt.comp z (hasFDerivAt_snd (p := z))).congr_fderiv ?_
  ext <;> simp

/-- The map $`p \mapsto u_1(p_1) - u_2(p_2)` of two scalar variables, where {lean}`u₁` and
{lean}`u₂` have derivatives {lean}`a` at {lean}`z` and {lean}`b` at {lean}`w`, has derivative
$`(s, t) \mapsto s \cdot a - t \cdot b` at $`(z, w)`. -/
theorem _root_.HasDerivAt.hasFDerivAt_comp_fst_sub_comp_snd {u₁ u₂ : 𝕜 → G} {a b : G} {z w : 𝕜}
    (h₁ : HasDerivAt u₁ a z) (h₂ : HasDerivAt u₂ b w) :
    HasFDerivAt (fun p : 𝕜 × 𝕜 ↦ u₁ p.1 - u₂ p.2)
      ((ContinuousLinearMap.fst 𝕜 𝕜 𝕜).smulRight a - (ContinuousLinearMap.snd 𝕜 𝕜 𝕜).smulRight b)
      (z, w) := by
  refine ((h₁.hasFDerivAt.comp (z, w) (hasFDerivAt_fst (p := (z, w)))).sub
    (h₂.hasFDerivAt.comp (z, w) (hasFDerivAt_snd (p := (z, w))))).congr_fderiv ?_
  ext <;> simp

/-- *The chain rule along a graph.* If {lean}`f` has derivative {lean}`f'` at {lean}`(a, u a)` and
{lean}`u` has derivative {lean}`u'` at {lean}`a`, then {lean}`fun x ↦ f (x, u x)` has derivative
{lean}`f'` composed with the derivative $`x \mapsto (x, u' x)` of the graph map. -/
theorem _root_.HasFDerivAt.comp_graph {u : E → F} {u' : E →L[𝕜] F} {f : E × F → G}
    {f' : E × F →L[𝕜] G} (hf : HasFDerivAt f f' (a, u a)) (hu : HasFDerivAt u u' a) :
    HasFDerivAt (fun x ↦ f (x, u x)) (f'.comp ((ContinuousLinearMap.id 𝕜 E).prod u')) a :=
  hf.comp a ((hasFDerivAt_id a).prodMk hu)

/-- Chain rule for composing two fiber maps over a change of base {lean}`k`. The first
fiber map reads the base at {lean}`k a`, while the second reads it at {lean}`a`. -/
theorem _root_.HasFDerivAt.fiberComp {E' H : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {k : E → E'} {g : E' × F → G} {l : E × G → H}
    {k' : E →L[𝕜] E'} {g' : E' × F →L[𝕜] G} {l' : E × G →L[𝕜] H}
    (hk : HasFDerivAt k k' a) (hg : HasFDerivAt g g' (k a, b))
    (hl : HasFDerivAt l l' (a, g (k a, b))) :
    HasFDerivAt (fun p : E × F ↦ l (p.1, g (k p.1, p.2)))
      (l'.comp ((ContinuousLinearMap.fst 𝕜 E F).prod
        (g'.comp (k'.prodMap (ContinuousLinearMap.id 𝕜 F))))) (a, b) :=
  hl.comp (a, b) (hasFDerivAt_fst.prodMk
    (hg.comp (a, b) (hk.prodMap (a, b) (hasFDerivAt_id b))))

/-- *The chain rule for a superposition.* If {lean}`A` has derivative {lean}`A'` at
{lean}`(a, u a)`, as a function on $`E \times F`, and {lean}`u` has derivative {lean}`u'` at
{lean}`a`, then {lean}`fun y ↦ A y (u y)` has derivative $`\partial_x A + \partial_s A \circ u'` at
{lean}`a`, where $`\partial_x A = A' \circ \operatorname{inl}` and
$`\partial_s A = A' \circ \operatorname{inr}` are the partial derivatives of {lean}`A`. -/
theorem _root_.HasFDerivAt.superposition {A : E → F → G} {A' : E × F →L[𝕜] G} {u : E → F}
    {u' : E →L[𝕜] F} (hA : HasFDerivAt (Function.uncurry A) A' (a, u a))
    (hu : HasFDerivAt u u' a) :
    HasFDerivAt (fun y ↦ A y (u y)) (A'.comp (.inl 𝕜 E F) + (A'.comp (.inr 𝕜 E F)).comp u') a :=
  (hA.comp_graph hu).congr_fderiv <| by
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- *The chain rule along a graph.* The derivative of {lean}`fun x ↦ f (x, u x)` is the derivative
of {lean}`f` in the first variable plus its derivative in the second variable applied to the
derivative of {lean}`u`. -/
theorem fderiv_comp_graph_apply {u : E → F} {f : E × F → G} (hu : DifferentiableAt 𝕜 u a)
    (hf : DifferentiableAt 𝕜 f (a, u a)) (v : E) :
    fderiv 𝕜 (fun x ↦ f (x, u x)) a v =
      fderiv 𝕜 f (a, u a) (v, 0) + fderiv 𝕜 (fun y ↦ f (a, y)) (u a) (fderiv 𝕜 u a v) := by
  rw [(hf.hasFDerivAt.comp_graph hu.hasFDerivAt).fderiv, fderiv_slice_right hf,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  simp

/-- *The chain rule along a graph over the second factor.* If {lean}`f` is differentiable at
{lean}`(z.2, u z)` and {lean}`u` at {lean}`z`, then the derivative of $`w \mapsto f(w_2, u(w))` at
{lean}`z` is that of {lean}`f` composed with the derivative $`v \mapsto (v_2, du(v))` of
{lean}`fun w : E × F ↦ (w.2, u w)`.
-/
theorem fderiv_comp_snd_prodMk {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {f : F × H → G} {u : E × F → H} {z : E × F} (hf : DifferentiableAt 𝕜 f (z.2, u z))
    (hu : DifferentiableAt 𝕜 u z) :
    fderiv 𝕜 (fun w ↦ f (w.2, u w)) z =
      (fderiv 𝕜 f (z.2, u z)).comp ((ContinuousLinearMap.snd 𝕜 E F).prod (fderiv 𝕜 u z)) :=
  (hf.hasFDerivAt.comp z (hasFDerivAt_snd.prodMk hu.hasFDerivAt)).fderiv

/-- The derivative of {lean}`fun x ↦ f (x, u x)` has norm at most $`\|Df\| \max(1, \|Du\|)`. -/
theorem norm_fderiv_comp_graph_le {u : E → F} {f : E × F → G} (hu : DifferentiableAt 𝕜 u a)
    (hf : DifferentiableAt 𝕜 f (a, u a)) :
    ‖fderiv 𝕜 (fun x ↦ f (x, u x)) a‖ ≤ ‖fderiv 𝕜 f (a, u a)‖ * max 1 ‖fderiv 𝕜 u a‖ := by
  rw [(hf.hasFDerivAt.comp_graph hu.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_id_prod_le _) (norm_nonneg _))

/-- Along maps $`u_i` with values in {lean}`K` and $`\|Du_i\| \le M` on a compact set {lean}`C`, the
derivatives of $`x \mapsto f(x, u_i(x))` are uniformly bounded on {lean}`C`, for {lean}`f` of class
$`C^1` on an open set containing $`C \times K`. -/
theorem exists_bound_norm_fderiv_comp_graph {ι : Type*} {f : E × F → G} {W : Set (E × F)}
    {C : Set E} {K : Set F} {u : ι → E → F} {M : ℝ} (hW : IsOpen W) (hf : ContDiffOn 𝕜 1 f W)
    (hC : IsCompact C) (hK : IsCompact K) (hCKW : C ×ˢ K ⊆ W) (huK : ∀ i, Set.MapsTo (u i) C K)
    (hdu : ∀ i, ∀ x ∈ C, DifferentiableAt 𝕜 (u i) x)
    (hM : ∀ i, ∀ x ∈ C, ‖fderiv 𝕜 (u i) x‖ ≤ M) :
    ∃ B, ∀ i, ∀ x ∈ C, ‖fderiv 𝕜 (fun y ↦ f (y, u i y)) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hC.prod hK).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hW le_rfl).mono hCKW)
  refine ⟨B * max 1 M, fun i x hx ↦ ?_⟩
  have hmem : (x, u i x) ∈ C ×ˢ K := ⟨hx, huK i hx⟩
  have hB' := hB _ hmem
  refine (norm_fderiv_comp_graph_le (hdu i x hx) ((hf.differentiableOn one_ne_zero).differentiableAt
    (hW.mem_nhds (hCKW hmem)))).trans ?_
  exact mul_le_mul hB' (max_le_max le_rfl (hM i x hx)) (by positivity) ((norm_nonneg _).trans hB')

/-- Along a differentiable graph through a point where the derivative in the second variable
vanishes, the derivative of a function on a product equals the derivative of its first-variable
slice. -/
theorem _root_.HasFDerivAt.fderiv_comp_graph_eq_fderiv_slice_of_fderiv_right_eq_zero
    {u : E → F} {f : E × F → G} {f' : E × F →L[𝕜] G}
    (hf : HasFDerivAt f f' (a, u a)) (hu : DifferentiableAt 𝕜 u a)
    (hzero : fderiv 𝕜 (fun y ↦ f (a, y)) (u a) = 0) :
    fderiv 𝕜 (fun x ↦ f (x, u x)) a = fderiv 𝕜 (fun x ↦ f (x, u a)) a := by
  ext v
  rw [fderiv_comp_graph_apply hu hf.differentiableAt v, hzero,
    fderiv_slice_left hf.differentiableAt]
  simp

/-- If the spatial derivative vanishes at {lean}`(a, u a)`, following a differentiable graph through
{lean}`u a` gives the same parameter derivative as holding the spatial point fixed at {lean}`u a`.
In particular, this applies when the spatial slice is locally constant near {lean}`u a`. -/
theorem _root_.HasFDerivAt.comp_graph_of_fderiv_right_eq_zero
    {u : E → F} {f : E × F → G} {f' : E × F →L[𝕜] G}
    (hf : HasFDerivAt f f' (a, u a)) (hu : DifferentiableAt 𝕜 u a)
    (hzero : fderiv 𝕜 (fun y ↦ f (a, y)) (u a) = 0) :
    HasFDerivAt (fun x ↦ f (x, u x)) (f'.comp (ContinuousLinearMap.inl 𝕜 E F)) a := by
  have hcomp := (hf.comp_graph hu.hasFDerivAt).differentiableAt.hasFDerivAt
  rw [hf.fderiv_comp_graph_eq_fderiv_slice_of_fderiv_right_eq_zero hu hzero,
    fderiv_slice_left hf.differentiableAt, hf.fderiv] at hcomp
  exact hcomp

/-- If a differentiable function on a product has horizontal slice derivative {lean}`A` and vertical
slice derivative the identity, then its graph map has derivative the canonical shear by {lean}`A`.
-/
theorem _root_.DifferentiableAt.hasFDerivAt_fst_prodMk_of_slices
    {u : E × F → F} {A : E →L[𝕜] F}
    (hu : DifferentiableAt 𝕜 u (a, b))
    (hx : HasFDerivAt (fun x ↦ u (x, b)) A a)
    (hy : HasFDerivAt (fun y ↦ u (a, y)) (ContinuousLinearMap.id 𝕜 F) b) :
    HasFDerivAt (fun p : E × F ↦ (p.1, u p))
      ((ContinuousLinearEquiv.refl 𝕜 E).skewProd
        (ContinuousLinearEquiv.refl 𝕜 F) A : (E × F) →L[𝕜] (E × F))
      (a, b) := by
  have huDeriv := hu.hasFDerivAt
  have hx' (v : E) : fderiv 𝕜 u (a, b) (v, 0) = A v := by
    have hcomp := huDeriv.comp a (hasFDerivAt_prodMk_left (𝕜 := 𝕜) a b)
    have heq := hcomp.unique hx
    simpa using congrArg (fun L : E →L[𝕜] F ↦ L v) heq
  have hy' (w : F) : fderiv 𝕜 u (a, b) (0, w) = w := by
    have hcomp := huDeriv.comp b (hasFDerivAt_prodMk_right (𝕜 := 𝕜) a b)
    have heq := hcomp.unique hy
    simpa using congrArg (fun L : F →L[𝕜] F ↦ L w) heq
  have htotal (q : E × F) : fderiv 𝕜 u (a, b) q = A q.1 + q.2 := by
    calc
      fderiv 𝕜 u (a, b) q =
          fderiv 𝕜 u (a, b) (q.1, 0) + fderiv 𝕜 u (a, b) (0, q.2) := by
            rw [← map_add]
            congr 2
            ext <;> simp
      _ = A q.1 + q.2 := by rw [hx', hy']
  have hderiv := hasFDerivAt_fst.prodMk huDeriv
  convert hderiv using 1
  apply ContinuousLinearMap.ext
  intro q
  simpa [add_comm] using congrArg (fun z : F ↦ (q.1, z)) (htotal q).symm

section CoordinateLines

variable {u : 𝕜 × F → G}

/-- The horizontal line $`s \mapsto (s, b)` has velocity $`(1, 0)`. -/
theorem hasDerivAt_prodMk_left (s : 𝕜) (b : F) :
    HasDerivAt (fun s : 𝕜 ↦ (s, b)) ((1 : 𝕜), (0 : F)) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s b)

/-- The vertical line $`t \mapsto (a, t)` has velocity $`(0, 1)`. -/
theorem hasDerivAt_prodMk_right (a : E) (t : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ (a, t)) ((0 : E), (1 : 𝕜)) t :=
  (hasDerivAt_const t a).prodMk (hasDerivAt_id t)

/-- Where {lean}`u` is differentiable, its partial derivative in the first variable is its
derivative applied to $`(1, 0)`. -/
theorem hasDerivAt_slice_left {s : 𝕜} {b : F} (hu : DifferentiableAt 𝕜 u (s, b)) :
    HasDerivAt (fun s ↦ u (s, b)) (fderiv 𝕜 u (s, b) (1, 0)) s :=
  hu.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left s b)

/-- Where $`v = (v_1, v_2)` is differentiable, the partial derivative of $`v_1` in the first
variable is the first component of the derivative of {lean}`v` applied to $`(1, 0)`. -/
theorem hasDerivAt_fst_slice_left {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {v : 𝕜 × F → G × H} {s : 𝕜} {b : F} (hv : DifferentiableAt 𝕜 v (s, b)) :
    HasDerivAt (fun s ↦ (v (s, b)).1) (fderiv 𝕜 v (s, b) (1, 0)).1 s :=
  (ContinuousLinearMap.fst 𝕜 G H).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_slice_left hv)

/-- Where $`v = (v_1, v_2)` is differentiable, the partial derivative of $`v_2` in the first
variable is the second component of the derivative of {lean}`v` applied to $`(1, 0)`. -/
theorem hasDerivAt_snd_slice_left {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {v : 𝕜 × F → G × H} {s : 𝕜} {b : F} (hv : DifferentiableAt 𝕜 v (s, b)) :
    HasDerivAt (fun s ↦ (v (s, b)).2) (fderiv 𝕜 v (s, b) (1, 0)).2 s :=
  (ContinuousLinearMap.snd 𝕜 G H).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_slice_left hv)

/-- Where {lean}`u` is differentiable, its derivative applied to $`(1, 0)` is its partial derivative
in the first variable. -/
theorem fderiv_apply_mk_one_zero {z : 𝕜 × F} (hu : DifferentiableAt 𝕜 u z) :
    fderiv 𝕜 u z (1, 0) = deriv (fun s ↦ u (s, z.2)) z.1 :=
  (hasDerivAt_slice_left (s := z.1) (b := z.2) hu).deriv.symm

/-- The derivative in the first variable of a first partial derivative
$`\operatorname{fderiv}(\mathbb{k}, u) \cdot v` is the second derivative of {lean}`u` in the
direction $`(1, 0)`. -/
theorem hasDerivAt_fderiv_apply_fst {s : 𝕜} {b : F} (hu : DifferentiableAt 𝕜 (fderiv 𝕜 u) (s, b))
    (v : 𝕜 × F) :
    HasDerivAt (fun s ↦ fderiv 𝕜 u (s, b) v) (fderiv 𝕜 (fderiv 𝕜 u) (s, b) (1, 0) v) s := by
  simpa [Function.comp_def] using
    (hu.hasFDerivAt.clm_apply (hasFDerivAt_const v _)).comp_hasDerivAt s
      (hasDerivAt_prodMk_left s b)

end CoordinateLines

/-- Where {lean}`u` is differentiable, its partial derivative in the second variable is its
derivative applied to $`(0, 1)`. -/
theorem hasDerivAt_slice_right {u : E × 𝕜 → G} {a : E} {t : 𝕜}
    (hu : DifferentiableAt 𝕜 u (a, t)) :
    HasDerivAt (fun t ↦ u (a, t)) (fderiv 𝕜 u (a, t) (0, 1)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodMk_right a t)

/-- A map fixing the horizontal line $`\mathbb{k} \times \{b\}` pointwise has derivative fixing the
direction $`(1, 0)` of the line at its points where it is differentiable. -/
theorem fderiv_apply_one_zero_of_forall_apply_mk_eq {u : 𝕜 × F → 𝕜 × F} {x : 𝕜} {b : F}
    (hu : DifferentiableAt 𝕜 u (x, b)) (hline : ∀ s : 𝕜, u (s, b) = (s, b)) :
    fderiv 𝕜 u (x, b) (1, 0) = (1, 0) := by
  rw [fderiv_apply_mk_one_zero hu]
  simpa only [hline] using (hasDerivAt_prodMk_left x b).deriv

/-- A map fixing a vertical segment $`\{a\} \times [c, d]`, $`c < d`, pointwise has derivative
fixing the direction $`(0, 1)` of the segment at its points where it is differentiable. The
derivative along the segment is one-sided at its ends. -/
theorem fderiv_apply_zero_one_of_forall_apply_mk_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E × ℝ → E × ℝ} {a : E} {c d t : ℝ} (hcd : c < d)
    (hu : DifferentiableAt ℝ u (a, t)) (hseg : ∀ y ∈ Set.Icc c d, u (a, y) = (a, y))
    (ht : t ∈ Set.Icc c d) : fderiv ℝ u (a, t) (0, 1) = (0, 1) :=
  (uniqueDiffOn_Icc hcd t ht).eq_deriv _ (hasDerivAt_slice_right hu).hasDerivWithinAt
    ((hasDerivAt_prodMk_right a t).hasDerivWithinAt.congr (fun y hy ↦ hseg y hy) (hseg t ht))

/-- A map of the plane fixing pointwise the horizontal line $`\mathbb{R} \times \{b\}` and a
vertical segment $`\{a\} \times [c, d]`, $`c < d`, through $`(a, b)` is tangent to the identity at
$`(a, b)` when it is differentiable there. -/
theorem fderiv_eq_id_of_forall_apply_mk_eq {u : ℝ × ℝ → ℝ × ℝ} {a b c d : ℝ} (hcd : c < d)
    (hu : DifferentiableAt ℝ u (a, b)) (hline : ∀ s : ℝ, u (s, b) = (s, b))
    (hseg : ∀ y ∈ Set.Icc c d, u (a, y) = (a, y)) (hb : b ∈ Set.Icc c d) :
    fderiv ℝ u (a, b) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [← Prod.mk.eta (p := v), ContinuousLinearMap.apply_mk_eq_smul_add_smul,
    fderiv_apply_one_zero_of_forall_apply_mk_eq hu hline,
    fderiv_apply_zero_one_of_forall_apply_mk_eq hcd hu hseg hb]
  simp

/-- Near {lean}`a`, the partial derivative $`(f(s))'(t)` in the scalar second variable of a family
{lean}`f` whose uncurried form is $`C^1` at $`(a, t)` is the derivative of
$`\operatorname{uncurry}(f)` at $`(s, t)` applied to $`(0, 1)`. -/
theorem eventually_deriv_eq_fderiv_slice {f : E → 𝕜 → G} {a : E} {t : 𝕜}
    (hf : ContDiffAt 𝕜 1 (Function.uncurry f) (a, t)) :
    (fun s ↦ deriv (f s) t) =ᶠ[nhds a] fun s ↦ fderiv 𝕜 (Function.uncurry f) (s, t) (0, 1) := by
  have hdiff : ∀ᶠ s in nhds a, DifferentiableAt 𝕜 (Function.uncurry f) (s, t) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := a)).preimage_mem_nhds
      ((hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero)
  exact hdiff.mono fun s hs ↦ (hasDerivAt_slice_right hs).deriv

/-- Where $`v = (v_1, v_2)` is differentiable, the partial derivative of $`v_1` in the second
variable is the first component of the derivative of {lean}`v` applied to $`(0, 1)`. -/
theorem hasDerivAt_fst_slice_right {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {v : E × 𝕜 → G × H} {a : E} {t : 𝕜} (hv : DifferentiableAt 𝕜 v (a, t)) :
    HasDerivAt (fun t ↦ (v (a, t)).1) (fderiv 𝕜 v (a, t) (0, 1)).1 t :=
  (ContinuousLinearMap.fst 𝕜 G H).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_right hv)

/-- Where $`v = (v_1, v_2)` is differentiable, the partial derivative of $`v_2` in the second
variable is the second component of the derivative of {lean}`v` applied to $`(0, 1)`. -/
theorem hasDerivAt_snd_slice_right {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {v : E × 𝕜 → G × H} {a : E} {t : 𝕜} (hv : DifferentiableAt 𝕜 v (a, t)) :
    HasDerivAt (fun t ↦ (v (a, t)).2) (fderiv 𝕜 v (a, t) (0, 1)).2 t :=
  (ContinuousLinearMap.snd 𝕜 G H).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_right hv)

/-- Where $`v = (X, Y)` has $`\partial_y X(x, t) > 0` for all $`t` in an interval {lean}`J`, the
vertical slice $`t \mapsto X(x, t)` is strictly increasing on {lean}`J`. -/
theorem strictMonoOn_fst_slice_of_pos {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {v : E × ℝ → ℝ × H} {J : Set ℝ}
    (hJ : J.OrdConnected) {x : E} (hpos : ∀ t ∈ J, 0 < (fderiv ℝ v (x, t) (0, 1)).1) :
    StrictMonoOn (fun t ↦ (v (x, t)).1) J := by
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun s ↦ (v (x, s)).1) (fderiv ℝ v (x, t) (0, 1)).1 t :=
    hasDerivAt_fst_slice_right <| differentiableAt_of_fderiv_ne_zero fun h ↦
      (hpos t ht).ne' (by simp [h])
  exact strictMonoOn_of_hasDerivWithinAt_pos hJ.convex
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ hpos t (interior_subset ht)

/-- Where $`v = (X, Y)` has $`\partial_y X(x, t) < 0` for all $`t` in an interval {lean}`J`, the
vertical slice $`t \mapsto X(x, t)` is strictly decreasing on {lean}`J`. -/
theorem strictAntiOn_fst_slice_of_neg {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {v : E × ℝ → ℝ × H} {J : Set ℝ}
    (hJ : J.OrdConnected) {x : E} (hneg : ∀ t ∈ J, (fderiv ℝ v (x, t) (0, 1)).1 < 0) :
    StrictAntiOn (fun t ↦ (v (x, t)).1) J := by
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun s ↦ (v (x, s)).1) (fderiv ℝ v (x, t) (0, 1)).1 t :=
    hasDerivAt_fst_slice_right <| differentiableAt_of_fderiv_ne_zero fun h ↦
      (hneg t ht).ne (by simp [h])
  exact strictAntiOn_of_hasDerivWithinAt_neg hJ.convex
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ hneg t (interior_subset ht)

/-- *The Jacobian determinant on a preserved line.* If $`v = (X, Y)` is differentiable at $`(x, c)`
and maps the line $`y = c` into a horizontal line $`y = d`, then $`X_x Y_y` is the Jacobian
determinant of {lean}`v` at $`(x, c)`: along the line $`Y_x = 0`, so the determinant
$`X_x Y_y - X_y Y_x` is $`X_x Y_y`. -/
theorem fderiv_apply_one_zero_fst_mul_fderiv_apply_zero_one_snd_eq_det {v : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {c d x : 𝕜} (hd : DifferentiableAt 𝕜 v (x, c)) (hface : ∀ s, (v (s, c)).2 = d) :
    (fderiv 𝕜 v (x, c) (1, 0)).1 * (fderiv 𝕜 v (x, c) (0, 1)).2 = (fderiv 𝕜 v (x, c)).det := by
  -- `Y_x(x, c) = 0`, since `s ↦ Y(s, c)` is constant.
  have hYx := hasDerivAt_snd_slice_left hd
  rw [funext hface] at hYx
  rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
  simp [← (hasDerivAt_const x d).unique hYx]

/-- Where {lean}`u` is differentiable on a triple product $`E \times \mathbb{k} \times F`, its
partial derivative in the scalar middle variable is its derivative applied to $`(0, 1, 0)`. -/
theorem hasDerivAt_slice_right_left {u : E × 𝕜 × F → G} {a : E} {t : 𝕜} {c : F}
    (hu : DifferentiableAt 𝕜 u (a, t, c)) :
    HasDerivAt (fun t ↦ u (a, t, c)) (fderiv 𝕜 u (a, t, c) (0, 1, 0)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_prodMk_left t c))

/-- Where {lean}`u` is differentiable on a triple product $`E \times F \times \mathbb{k}`, its
partial derivative in the scalar last variable is its derivative applied to $`(0, 0, 1)`. -/
theorem hasDerivAt_slice_right_right {u : E × F × 𝕜 → G} {a : E} {b : F} {t : 𝕜}
    (hu : DifferentiableAt 𝕜 u (a, b, t)) :
    HasDerivAt (fun t ↦ u (a, b, t)) (fderiv 𝕜 u (a, b, t) (0, 0, 1)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_prodMk_right b t))

/-- Where {lean}`u` is differentiable, its partial derivative in the second variable has norm at
most the norm of its derivative. -/
theorem norm_deriv_slice_right_le {u : E × 𝕜 → G} {a : E} {t : 𝕜}
    (hu : DifferentiableAt 𝕜 u (a, t)) :
    ‖deriv (fun t ↦ u (a, t)) t‖ ≤ ‖fderiv 𝕜 u (a, t)‖ := by
  rw [(hasDerivAt_slice_right hu).deriv]
  simpa using (fderiv 𝕜 u (a, t)).le_opNorm ((0 : E), (1 : 𝕜))

/-- The partial derivative in the second variable of a map that is $`C^1` on an open set {lean}`U`
is continuous on every set {lean}`K` with $`\{a\} \times K \subseteq U`. -/
theorem _root_.ContDiffOn.continuousOn_deriv_slice_right {u : E × 𝕜 → G} {U : Set (E × 𝕜)}
    {a : E} {K : Set 𝕜} (hu : ContDiffOn 𝕜 1 u U) (hU : IsOpen U) (hKU : ∀ t ∈ K, (a, t) ∈ U) :
    ContinuousOn (deriv fun t ↦ u (a, t)) K := by
  have h : ContinuousOn (fun t ↦ fderiv 𝕜 u (a, t) ((0 : E), (1 : 𝕜))) K :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_const.prodMk continuous_id).continuousOn hKU).clm_apply continuousOn_const
  refine h.congr fun t ht ↦ ?_
  exact (hasDerivAt_slice_right ((hu.differentiableOn one_ne_zero _ (hKU t ht)).differentiableAt
    (hU.mem_nhds (hKU t ht)))).deriv

/-- The partial derivative in the second variable of a map {lean}`u`, evaluated along a continuous
graph $`a \mapsto (a, \varphi a)` at whose points {lean}`u` is $`C^1`, is continuous. -/
theorem continuous_deriv_slice_right_graph {u : E × 𝕜 → G} {φ : E → 𝕜} (hφ : Continuous φ)
    (hu : ∀ a, ContDiffAt 𝕜 1 u (a, φ a)) :
    Continuous fun a ↦ deriv (fun t ↦ u (a, t)) (φ a) := by
  have heq (a : E) : deriv (fun t ↦ u (a, t)) (φ a) = fderiv 𝕜 u (a, φ a) (0, 1) :=
    (hasDerivAt_slice_right ((hu a).differentiableAt one_ne_zero)).deriv
  simp only [heq]
  refine continuous_iff_continuousAt.2 fun a ↦ ContinuousAt.clm_apply ?_ continuousAt_const
  exact ContinuousAt.comp (g := fderiv 𝕜 u) (f := fun a ↦ (a, φ a))
    ((hu a).fderiv_right (m := 0) (by norm_num)).continuousAt
    (continuous_id.prodMk hφ).continuousAt

/-- For a $`C^1` map {lean}`f` on a product, $`t \mapsto df(a, t) v` is continuous. -/
theorem continuous_fderiv_apply_slice_right {f : E × F → G} (hf : ContDiff 𝕜 1 f) (a : E)
    (v : E × F) : Continuous fun t ↦ fderiv 𝕜 f (a, t) v :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
    (Continuous.prodMk_right a)

/-- The derivative $`\operatorname{fderiv}(\mathbb{k}, f(a), y)` of the second-variable slices of a
$`C^1` function of $`(a, y)` is continuous in $`(a, y)`. -/
theorem continuous_fderiv_slice_right {f : E → F → G}
    (hf : ContDiff 𝕜 1 fun p : E × F ↦ f p.1 p.2) :
    Continuous fun p : E × F ↦ fderiv 𝕜 (f p.1) p.2 :=
  (ContDiff.fderiv (f := fun (q : E × F) y ↦ f q.1 y)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) (contDiff_snd (n := 0)) (by simp)).continuous

/-- The derivatives $`\operatorname{fderiv}(\mathbb{k}, f(a), y)` of the second-variable slices of
{lean}`f` vanish outside the topological support of $`(a, y) \mapsto f a y`. -/
theorem tsupport_fderiv_slice_right_subset {E : Type*} [TopologicalSpace E] (f : E → F → G) :
    tsupport (fun p : E × F ↦ fderiv 𝕜 (f p.1) p.2) ⊆ tsupport fun p : E × F ↦ f p.1 p.2 := by
  refine closure_minimal (fun p hp ↦ by_contra fun hpf ↦ hp ?_) (isClosed_tsupport _)
  -- Near a point outside the support, the slice through it vanishes.
  have h : f p.1 =ᶠ[nhds p.2] fun _ ↦ 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hpf).comp_tendsto
      (continuous_const.prodMk continuous_id).continuousAt
  simp [h.fderiv_eq]

open scoped Topology in
/-- A spatial support bound shared by nearby slices also bounds the support of the
derivative in the scalar parameter. -/
theorem tsupport_deriv_slice_fst_subset {P : Type*} [TopologicalSpace P]
    {f : 𝕜 → P → G} {t : 𝕜} {K : Set P} (hK : IsClosed K)
    (hzero : ∀ᶠ s in 𝓝 t, ∀ x ∉ K, f s x = 0) :
    tsupport (fun x ↦ deriv (fun s ↦ f s x) t) ⊆ K := by
  refine closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx ?_) hK
  have h : (fun s ↦ f s x) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    hzero.mono fun s hs ↦ hs x hxK
  simpa only [deriv_const] using h.deriv_eq

/-- The derivative in the second variable of a first partial derivative
$`\operatorname{fderiv}(\mathbb{k}, u) \cdot v` is the second derivative of {lean}`u` in the
direction $`(0, 1)`. -/
theorem hasDerivAt_fderiv_apply_snd {u : E × 𝕜 → G} {a : E} {t : 𝕜}
    (hu : DifferentiableAt 𝕜 (fderiv 𝕜 u) (a, t)) (v : E × 𝕜) :
    HasDerivAt (fun t ↦ fderiv 𝕜 u (a, t) v) (fderiv 𝕜 (fderiv 𝕜 u) (a, t) (0, 1) v) t := by
  simpa [Function.comp_def] using
    (hu.hasFDerivAt.clm_apply (hasFDerivAt_const v _)).comp_hasDerivAt t
      (hasDerivAt_prodMk_right a t)

/-- The derivative along the line $`r \mapsto p + r \cdot q` of a first derivative
$`\operatorname{fderiv}(\mathbb{k}, u) \cdot v` is the second derivative
{lean}`fderiv 𝕜 (fderiv 𝕜 u) (p + s • q)` applied to {lean}`q` and then {lean}`v`, i.e. the
derivative in the direction {lean}`q` of $`\operatorname{fderiv}(\mathbb{k}, u) \cdot v`. -/
theorem hasDerivAt_fderiv_apply_line {u : E → G} {p q : E} {s : 𝕜}
    (hu : DifferentiableAt 𝕜 (fderiv 𝕜 u) (p + s • q)) (v : E) :
    HasDerivAt (fun r ↦ fderiv 𝕜 u (p + r • q) v) (fderiv 𝕜 (fderiv 𝕜 u) (p + s • q) q v) s := by
  have hline : HasDerivAt (fun r : 𝕜 ↦ p + r • q) q s := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const q).const_add p
  simpa [Function.comp_def] using
    (hu.hasFDerivAt.clm_apply (hasFDerivAt_const v _)).comp_hasDerivAt s hline

section ConstantAlongLines

variable [IsRCLikeNormedField 𝕜]

/-- A function on $`\mathbb{k} \times F`, for $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{k} = \mathbb{C}`, that is differentiable at every point of $`\mathbb{k} \times T` has
vanishing partial derivative in the first variable there exactly when it is constant along the
horizontal lines through {lean}`T`. -/
theorem fderiv_fst_eqOn_zero_iff {u : 𝕜 × F → G} {T : Set F}
    (hu : ∀ z ∈ (Set.univ : Set 𝕜) ×ˢ T, DifferentiableAt 𝕜 u z) :
    Set.EqOn (fun z ↦ fderiv 𝕜 u z (1, 0)) 0 ((Set.univ : Set 𝕜) ×ˢ T) ↔
      ∀ s, ∀ t ∈ T, u (s, t) = u (0, t) := by
  -- Along each horizontal line through `T`, the partial derivative is that of `r ↦ u (r, t)`.
  have hline (r : 𝕜) {t : F} (ht : t ∈ T) :
      HasDerivAt (fun r ↦ u (r, t)) (fderiv 𝕜 u (r, t) (1, 0)) r :=
    hasDerivAt_slice_left (hu (r, t) ⟨Set.mem_univ r, ht⟩)
  refine ⟨fun h s t ht ↦ ?_, fun h z hz ↦ ?_⟩
  · refine is_const_of_fderiv_eq_zero (fun r ↦ (hline r ht).differentiableAt) (fun r ↦ ?_) s 0
    have hr : fderiv 𝕜 u (r, t) (1, 0) = 0 := h ⟨Set.mem_univ r, ht⟩
    rw [(hline r ht).hasFDerivAt.fderiv, hr, ContinuousLinearMap.toSpanSingleton_zero]
  · have hz' := hline z.1 hz.2
    rw [show (fun r ↦ u (r, z.2)) = fun _ ↦ u (0, z.2) from funext fun r ↦ h r z.2 hz.2] at hz'
    exact hz'.unique (hasDerivAt_const _ _)

/-- A differentiable function on $`\mathbb{k} \times F`, for $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{k} = \mathbb{C}`, whose partial derivative in the first variable vanishes everywhere is
constant along every horizontal line. -/
theorem apply_eq_apply_zero_of_fderiv_fst_eq_zero {u : 𝕜 × F → G} (hu : Differentiable 𝕜 u)
    (h : ∀ z, fderiv 𝕜 u z (1, 0) = 0) (s : 𝕜) (b : F) :
    u (s, b) = u (0, b) :=
  (fderiv_fst_eqOn_zero_iff (T := Set.univ) fun z _ ↦ hu z).1 (fun z _ ↦ h z) s b
    (Set.mem_univ b)

/-- A differentiable function on $`\mathbb{k} \times F`, for $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{k} = \mathbb{C}`, whose partial derivative in the first variable vanishes everywhere and
which tends to $`0` along a nontrivial filter {lean}`l` on each horizontal line, for instance as
$`s \to +\infty` when $`\mathbb{k} = \mathbb{R}`, vanishes identically. -/
theorem eq_zero_of_fderiv_fst_eq_zero_of_tendsto {u : 𝕜 × F → G} {l : Filter 𝕜} [l.NeBot]
    (hu : Differentiable 𝕜 u) (h : ∀ z, fderiv 𝕜 u z (1, 0) = 0)
    (hdecay : ∀ t, Filter.Tendsto (fun r ↦ u (r, t)) l (nhds 0)) :
    u = 0 := by
  funext ⟨s, t⟩
  have hc := apply_eq_apply_zero_of_fderiv_fst_eq_zero hu h
  have hlim := hdecay t
  simp only [hc] at hlim
  rw [Pi.zero_apply, hc s t]
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end ConstantAlongLines

section FstClmApplySnd

open Set

variable {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]

/-- Differentiate {lean}`fun w : E × F ↦ (w.1, A w.1 w.2)` on $`E \times F`, where {lean}`A` varies
differentiably within {lean}`t` at {lean}`p.1` and is applied to the second coordinate. -/
theorem _root_.HasFDerivWithinAt.fst_prodMk_clm_apply_snd {A : E → F →L[𝕜] G}
    {A' : E →L[𝕜] F →L[𝕜] G} {s : Set (E × F)}
    {t : Set E} {p : E × F} (hA : HasFDerivWithinAt A A' t p.1) (hs : Set.MapsTo Prod.fst s t) :
    HasFDerivWithinAt (fun w : E × F ↦ (w.1, A w.1 w.2))
      ((ContinuousLinearMap.fst 𝕜 E F).prod
        ((A p.1).comp (ContinuousLinearMap.snd 𝕜 E F) +
          (A'.comp (ContinuousLinearMap.fst 𝕜 E F)).flip p.2)) s p :=
  hasFDerivWithinAt_fst.prodMk
    ((hA.comp p hasFDerivWithinAt_fst hs).clm_apply hasFDerivWithinAt_snd)

/-- The derivative within {lean}`s ×ˢ univ` of {lean}`fun a : X × V ↦ (F a.1, C a.1 a.2)` at
$`(a_0, v)`, evaluated at $`(h, w)`, for $`F : X \to Y` and {lean}`C : X → V →L[𝕜] W` differentiable
within {lean}`s` at {lean}`a₀`, is $`(DF(h), DC(h)(v) + C(a_0)(w))`. -/
theorem fderivWithin_prodMk_fst_clm_apply_snd {s : Set X} {a₀ : X} {F : X → Y}
    {C : X → V →L[𝕜] W} (hF : DifferentiableWithinAt 𝕜 F s a₀)
    (hC : DifferentiableWithinAt 𝕜 C s a₀) (hs : UniqueDiffWithinAt 𝕜 s a₀) {v : V} (h : X)
    (w : V) :
    (fderivWithin 𝕜 (fun a : X × V ↦ (F a.1, C a.1 a.2)) (s ×ˢ univ) (a₀, v)) (h, w) =
      (fderivWithin 𝕜 F s a₀ h, fderivWithin 𝕜 C s a₀ h v + C a₀ w) := by
  have hmaps : MapsTo (Prod.fst : X × V → X) (s ×ˢ univ) s := fun _ hx ↦ hx.1
  have huniq : UniqueDiffWithinAt 𝕜 (s ×ˢ univ) (a₀, v) :=
    hs.prod uniqueDiffWithinAt_univ
  -- The calculus lemmas below are stated for explicit compositions with the two projections.
  -- The `change` steps only eta-expand those compositions and their derivatives.
  have hFp : DifferentiableWithinAt 𝕜 (fun a : X × V ↦ F a.1) (s ×ˢ univ) (a₀, v) := by
    change DifferentiableWithinAt 𝕜 (F ∘ Prod.fst) (s ×ˢ univ) (a₀, v)
    exact hF.comp (a₀, v) differentiableWithinAt_fst hmaps
  have hCp : DifferentiableWithinAt 𝕜 (fun a : X × V ↦ C a.1) (s ×ˢ univ) (a₀, v) := by
    change DifferentiableWithinAt 𝕜 (C ∘ Prod.fst) (s ×ˢ univ) (a₀, v)
    exact hC.comp (a₀, v) differentiableWithinAt_fst hmaps
  have hAp : DifferentiableWithinAt 𝕜 (fun a : X × V ↦ C a.1 a.2) (s ×ˢ univ) (a₀, v) :=
    hCp.clm_apply differentiableWithinAt_snd
  have hFp_eq := fderivWithin_comp (a₀, v) hF differentiableWithinAt_fst hmaps huniq
  change fderivWithin 𝕜 (fun a : X × V ↦ F a.1) (s ×ˢ univ) (a₀, v) = _ at hFp_eq
  have hCp_eq := fderivWithin_comp (a₀, v) hC differentiableWithinAt_fst hmaps huniq
  change fderivWithin 𝕜 (fun a : X × V ↦ C a.1) (s ×ˢ univ) (a₀, v) = _ at hCp_eq
  have hAp_eq := fderivWithin_clm_apply huniq hCp differentiableWithinAt_snd
  change fderivWithin 𝕜 (fun a : X × V ↦ C a.1 a.2) (s ×ˢ univ) (a₀, v) = _ at hAp_eq
  have hfst_app : (fderivWithin 𝕜 (Prod.fst : X × V → X) (s ×ˢ univ) (a₀, v)) (h, w) = h := by
    rw [fderivWithin_fst huniq]
    rfl
  have hsnd_app : (fderivWithin 𝕜 (Prod.snd : X × V → V) (s ×ˢ univ) (a₀, v)) (h, w) = w := by
    rw [fderivWithin_snd huniq]
    rfl
  rw [hFp.fderivWithin_prodMk hAp huniq, ContinuousLinearMap.prod_apply, hFp_eq,
    hAp_eq, hCp_eq]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply]
  rw [hfst_app, hsnd_app, add_comm]

/-- The derivative of $`(z, v) \mapsto g z v` at $`(x, v)`, restricted to the second factor, is
{lean}`g x`. -/
theorem fderiv_clm_apply_comp_inr {g : E → F →L[𝕜] G} {x : E} (hg : DifferentiableAt 𝕜 g x)
    (v : F) :
    (fderiv 𝕜 (fun p : E × F ↦ g p.1 p.2) (x, v)).comp (ContinuousLinearMap.inr 𝕜 E F) = g x := by
  have hd := ((hg.hasFDerivAt.comp (x, v) (hasFDerivAt_fst (𝕜 := 𝕜) (p := (x, v)))).clm_apply
    (hasFDerivAt_snd (𝕜 := 𝕜) (p := (x, v)))).fderiv
  dsimp only [Function.comp_def] at hd
  ext w
  simp [hd]

/-- The derivative of $`v \mapsto \pi(v_1)(S(v))` at {lean}`u`, for a family
{lean}`π : E → F →L[𝕜] G` of continuous linear maps with derivative {lean}`π'` at {lean}`u.1` and
$`S : E \times X \to F` with derivative {lean}`S'` at {lean}`u`:
$`\pi(u_1) \circ S' + (v \mapsto \pi'(v_1)(S(u)))`. -/
theorem _root_.HasFDerivAt.clm_comp_fst_apply {π : E → F →L[𝕜] G} {π' : E →L[𝕜] F →L[𝕜] G}
    {S : E × X → F} {S' : E × X →L[𝕜] F} {u : E × X} (hπ : HasFDerivAt π π' u.1)
    (hS : HasFDerivAt S S' u) :
    HasFDerivAt (fun v ↦ π v.1 (S v))
      (π u.1 ∘L S' + π'.flip (S u) ∘L ContinuousLinearMap.fst 𝕜 E X) u :=
  (HasFDerivAt.clm_apply (hπ.comp u hasFDerivAt_fst) hS).congr_fderiv (by ext <;> simp)

/-- The strict derivative of $`v \mapsto \pi(v_1)(S(v))` at {lean}`u`, for a family
{lean}`π : E → F →L[𝕜] G` of continuous linear maps with strict derivative {lean}`π'` at {lean}`u.1`
and $`S : E \times X \to F` with strict derivative {lean}`S'` at {lean}`u`:
$`\pi(u_1) \circ S' + (v \mapsto \pi'(v_1)(S(u)))`. -/
theorem _root_.HasStrictFDerivAt.clm_comp_fst_apply {π : E → F →L[𝕜] G}
    {π' : E →L[𝕜] F →L[𝕜] G} {S : E × X → F} {S' : E × X →L[𝕜] F} {u : E × X}
    (hπ : HasStrictFDerivAt π π' u.1) (hS : HasStrictFDerivAt S S' u) :
    HasStrictFDerivAt (fun v ↦ π v.1 (S v))
      (π u.1 ∘L S' + π'.flip (S u) ∘L ContinuousLinearMap.fst 𝕜 E X) u :=
  (HasStrictFDerivAt.clm_apply (hπ.comp u hasStrictFDerivAt_fst) hS).congr_fderiv
    (by ext <;> simp)

end FstClmApplySnd

/-- The product $`\eta(t) \cdot u(t, x)` of a function of the first variable alone and a function on
the product, with values in a normed commutative algebra, has the expected derivative. -/
theorem hasFDerivAt_mul_fst {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {η : E → 𝔸}
    {u : E × F → 𝔸} {q : E × F} (hηd : DifferentiableAt 𝕜 η q.1) (hud : DifferentiableAt 𝕜 u q) :
    HasFDerivAt (fun p : E × F ↦ η p.1 * u p)
      (η q.1 • fderiv 𝕜 u q + u q • (fderiv 𝕜 η q.1).comp (ContinuousLinearMap.fst 𝕜 E F)) q :=
  (hηd.hasFDerivAt.comp q hasFDerivAt_fst).mul hud.hasFDerivAt

/-- A bound for the derivative at {lean}`q` of the product $`\eta(t) \cdot u(t, x)` from bounds on
{lean}`η` and {lean}`fderiv 𝕜 η` at {lean}`q.1` and on {lean}`u` and {lean}`fderiv 𝕜 u` at
{lean}`q`. -/
theorem norm_fderiv_mul_fst_le {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {η : E → 𝔸}
    {u : E × F → 𝔸} {q : E × F} (hηd : DifferentiableAt 𝕜 η q.1) (hud : DifferentiableAt 𝕜 u q)
    {A A' M M' : ℝ} (hA : ‖η q.1‖ ≤ A) (hA' : ‖fderiv 𝕜 η q.1‖ ≤ A') (huM : ‖u q‖ ≤ M)
    (hDu : ‖fderiv 𝕜 u q‖ ≤ M') :
    ‖fderiv 𝕜 (fun p : E × F ↦ η p.1 * u p) q‖ ≤ A * M' + M * A' := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hM : 0 ≤ M := (norm_nonneg _).trans huM
  have hfst : ‖(fderiv 𝕜 η q.1).comp (ContinuousLinearMap.fst 𝕜 E F)‖ ≤ A' :=
    ((fderiv 𝕜 η q.1).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le 𝕜 E F)).trans hA')
  rw [(hasFDerivAt_mul_fst hηd hud).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
      (mul_le_mul hA hDu (norm_nonneg _) hA0)
  · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
      (mul_le_mul huM hfst (norm_nonneg _) hM)

/-- *The derivative of a change of fibre frame.* If $`f : E \to \mathbb{A}` has derivative
{lean}`f'` at {lean}`z`, the map $`(y, w) \mapsto (y, f(y) \cdot w)` has at $`(z, w)` the derivative
$`(u, n) \mapsto (u, f(z) \cdot n + w \cdot f'(u))`. -/
theorem hasFDerivAt_prodMk_fst_mul_snd {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {f : E → 𝔸} {f' : E →L[𝕜] 𝔸} {z : E} (hf : HasFDerivAt f f' z) (w : 𝔸) :
    HasFDerivAt (fun y : E × 𝔸 ↦ (y.1, f y.1 * y.2))
      ((ContinuousLinearMap.fst 𝕜 E 𝔸).prod
        (f z • ContinuousLinearMap.snd 𝕜 E 𝔸 + w • f'.comp (ContinuousLinearMap.fst 𝕜 E 𝔸)))
      (z, w) :=
  hasFDerivAt_fst.prodMk ((hf.comp (z, w) hasFDerivAt_fst).mul hasFDerivAt_snd)

/-- The {name}`fderiv` form of {name}`TauCeti.hasFDerivAt_prodMk_fst_mul_snd`: if
$`f : E \to \mathbb{A}` is differentiable at {lean}`z`, the derivative of
$`(y, w) \mapsto (y, f(y) \cdot w)` at $`(z, w)` is
$`(u, n) \mapsto (u, f(z) \cdot n + w \cdot Df(z)(u))`. -/
theorem fderiv_prodMk_fst_mul_snd {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {f : E → 𝔸} {z : E} (hf : DifferentiableAt 𝕜 f z) (w : 𝔸) :
    fderiv 𝕜 (fun y : E × 𝔸 ↦ (y.1, f y.1 * y.2)) (z, w) =
      (ContinuousLinearMap.fst 𝕜 E 𝔸).prod
        (f z • ContinuousLinearMap.snd 𝕜 E 𝔸 +
          w • (fderiv 𝕜 f z).comp (ContinuousLinearMap.fst 𝕜 E 𝔸)) :=
  (hasFDerivAt_prodMk_fst_mul_snd hf.hasFDerivAt w).fderiv

section LineMap

/-! ### The straight-line homotopy between two maps -/

/-- The derivative of the straight-line homotopy $`(x, t) \mapsto` {name}`AffineMap.lineMap`
$`(f(x), g(x), t)` from {lean}`f` to {lean}`g` at $`(x, t)`, applied to $`(v, s)`: its spatial part
interpolates between $`Df(x)(v)` and $`Dg(x)(v)`, and its time part is {lean}`s • (g x - f x)`. -/
theorem fderiv_lineMap_apply {f g : E → F} {x : E} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (t : 𝕜) (v : E) (s : 𝕜) :
    fderiv 𝕜 (fun p : E × 𝕜 ↦ AffineMap.lineMap (f p.1) (g p.1) p.2) (x, t) (v, s) =
      fderiv 𝕜 f x v + t • (fderiv 𝕜 g x v - fderiv 𝕜 f x v) + s • (g x - f x) := by
  have hfun : (fun p : E × 𝕜 ↦ AffineMap.lineMap (f p.1) (g p.1) p.2) =
      fun p ↦ f p.1 + p.2 • (g p.1 - f p.1) :=
    funext fun p ↦ by rw [AffineMap.lineMap_apply_module', add_comm]
  have hfst : HasFDerivAt (Prod.fst : E × 𝕜 → E) (ContinuousLinearMap.fst 𝕜 E 𝕜) (x, t) :=
    hasFDerivAt_fst
  have hf' := hf.hasFDerivAt.comp (x, t) hfst
  have hg' := hg.hasFDerivAt.comp (x, t) hfst
  have h : HasFDerivAt (fun p : E × 𝕜 ↦ f p.1 + p.2 • (g p.1 - f p.1)) _ (x, t) :=
    hf'.add (hasFDerivAt_snd.smul (hg'.sub hf'))
  rw [hfun, h.fderiv]
  simp [add_assoc]

/-- The time derivative of the straight-line homotopy from {lean}`f` to {lean}`g` at $`(x, t)` is
{lean}`g x - f x`. -/
theorem fderiv_lineMap_apply_zero_one {f g : E → F} {x : E} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (t : 𝕜) :
    fderiv 𝕜 (fun p : E × 𝕜 ↦ AffineMap.lineMap (f p.1) (g p.1) p.2) (x, t) (0, 1) =
      g x - f x := by
  simp [fderiv_lineMap_apply hf hg]

/-- For $`t \in [0, 1]`, the spatial derivative of the straight-line homotopy from {lean}`f` to
{lean}`g` at $`(x, t)` is a convex combination of $`Df(x)` and $`Dg(x)`, so its norm is at most any
common bound for their norms. -/
theorem norm_fderiv_lineMap_comp_inl_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {L : ℝ}
    (hfL : ‖fderiv ℝ f x‖ ≤ L) (hgL : ‖fderiv ℝ g x‖ ≤ L) :
    ‖(fderiv ℝ (fun p : E × ℝ ↦ AffineMap.lineMap (f p.1) (g p.1) p.2) (x, t)).comp
      (.inl ℝ E ℝ)‖ ≤ L := by
  have h : (fderiv ℝ (fun p : E × ℝ ↦ AffineMap.lineMap (f p.1) (g p.1) p.2) (x, t)).comp
      (.inl ℝ E ℝ) = fderiv ℝ f x + t • (fderiv ℝ g x - fderiv ℝ f x) := by
    ext v
    simp [fderiv_lineMap_apply hf hg]
  rw [h, ← mem_closedBall_zero_iff]
  exact (convex_closedBall (0 : E →L[ℝ] F) L).add_smul_sub_mem
    (mem_closedBall_zero_iff.2 hfL) (mem_closedBall_zero_iff.2 hgL) ht

end LineMap

section Reflection

open LinearIsometryEquiv (negFst)

variable {u : E × F → G}

/-- The derivative of the reflected map $`(s, t) \mapsto u(-s, t)` at {lean}`z` is the derivative of
{lean}`u` at {lean}`(-z.1, z.2)` precomposed with the reflection. -/
theorem fderiv_comp_neg_fst {z : E × F} :
    fderiv 𝕜 (fun w ↦ u (-w.1, w.2)) z =
      (fderiv 𝕜 u (-z.1, z.2)).comp
        ((negFst 𝕜 E F).toContinuousLinearEquiv : E × F →L[𝕜] E × F) := by
  have h : (fun w ↦ u (-w.1, w.2)) = u ∘ (negFst 𝕜 E F).toContinuousLinearEquiv := by
    funext w
    simp
  rw [h, ContinuousLinearEquiv.comp_right_fderiv]
  simp

/-- The derivative of the reflected map $`(s, t) \mapsto u(-s, t)` at {lean}`z` in a direction
$`(v, 0)` along the first factor is minus that of {lean}`u` at {lean}`(-z.1, z.2)`. -/
@[simp]
theorem fderiv_comp_neg_fst_apply_mk_zero {z : E × F} (v : E) :
    fderiv 𝕜 (fun w ↦ u (-w.1, w.2)) z (v, 0) = -fderiv 𝕜 u (-z.1, z.2) (v, 0) := by
  rw [fderiv_comp_neg_fst, ← map_neg]
  simp

/-- The derivative of the reflected map $`(s, t) \mapsto u(-s, t)` at {lean}`z` in a direction
$`(0, y)` along the second factor is that of {lean}`u` at {lean}`(-z.1, z.2)`. -/
@[simp]
theorem fderiv_comp_neg_fst_apply_zero_mk {z : E × F} (y : F) :
    fderiv 𝕜 (fun w ↦ u (-w.1, w.2)) z (0, y) = fderiv 𝕜 u (-z.1, z.2) (0, y) := by
  simp [fderiv_comp_neg_fst]

/-- The reflection $`(s, t) \mapsto (-s, t)` keeps the operator-norm distance of the derivative of a
map $`u : E \times \mathbb{k} \to G` to the derivative $`(s, t) \mapsto t \cdot v` of a map constant
along the first factor, such as a stationary cylinder: the distance for
{lean}`fun w : E × 𝕜 ↦ u (-w.1, w.2)` at {lean}`z` equals that for {lean}`u` at {lean}`(-z.1, z.2)`.
-/
theorem norm_fderiv_comp_neg_fst_sub_snd_smulRight {u : E × 𝕜 → G} {z : E × 𝕜} (v : G) :
    ‖fderiv 𝕜 (fun w ↦ u (-w.1, w.2)) z - (ContinuousLinearMap.snd 𝕜 E 𝕜).smulRight v‖ =
      ‖fderiv 𝕜 u (-z.1, z.2) - (ContinuousLinearMap.snd 𝕜 E 𝕜).smulRight v‖ := by
  -- The reflection fixes `snd.smulRight v` and preserves operator norms.
  rw [fderiv_comp_neg_fst, ← ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ (negFst 𝕜 E 𝕜)]
  congr 1
  ext <;> simp

end Reflection

end TauCeti

section Slice

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The derivative of a slice {lean}`fun y ↦ g (y, p.2)` of a map on a product that is
differentiable at {lean}`p`, in the first variable. -/
theorem DifferentiableAt.hasFDerivAt_slice_fst {g : E × H → G} {p : E × H}
    (hg : DifferentiableAt 𝕜 g p) :
    HasFDerivAt (fun y ↦ g (y, p.2)) ((fderiv 𝕜 g p).comp (ContinuousLinearMap.inl 𝕜 E H)) p.1 := by
  simpa [Function.comp_def] using
    hg.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)

/-- The derivative of a slice {lean}`fun t ↦ g (p.1, t)` of a map on a product that is
differentiable at {lean}`p`, in the second variable. -/
theorem DifferentiableAt.hasFDerivAt_slice_snd {g : E × H → G} {p : E × H}
    (hg : DifferentiableAt 𝕜 g p) :
    HasFDerivAt (fun t ↦ g (p.1, t)) ((fderiv 𝕜 g p).comp (ContinuousLinearMap.inr 𝕜 E H)) p.2 := by
  simpa [Function.comp_def] using
    hg.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)

end Slice

namespace HasStrictFDerivAt

open Filter Topology

variable {𝕜 E N G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Division by the normal coordinate to first order.* If {lean}`f` vanishes on the zero section
near $`(x, 0)` and has strict derivative {lean}`f'` at $`(x, 0)`, then
$`f (z, w) = f' (0, w) + o(\|w\|)` as $`(z, w) \to (x, 0)`. -/
theorem isLittleO_sub_apply_inr {f : E × N → G}
    {f' : E × N →L[𝕜] G} {x : E} (hf : HasStrictFDerivAt f f' (x, 0))
    (h₀ : ∀ᶠ z in 𝓝 x, f (z, 0) = 0) :
    (fun p : E × N ↦ f p - f' (0, p.2)) =o[𝓝 (x, 0)] fun p ↦ p.2 := by
  -- Compare `f p` with its value `0` at the foot `(p.1, 0)` of `p` on the zero section.
  have hT : Tendsto (fun p : E × N ↦ (p, (p.1, (0 : N)))) (𝓝 (x, 0)) (𝓝 ((x, 0), (x, 0))) :=
    tendsto_id.prodMk_nhds ((continuous_fst.prodMk continuous_const).tendsto' _ _ rfl)
  have h := (hf.isLittleO.comp_tendsto hT).congr_right (g₂ := fun p : E × N ↦ ((0 : E), p.2))
    fun p ↦ Prod.ext (by simp) (by simp)
  refine (h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)).trans_isBigO ?_
  · filter_upwards [(continuous_fst.tendsto (x, (0 : N))).eventually h₀] with p hp
    have hsub : p - (p.1, 0) = (0, p.2) := Prod.ext (by simp) (by simp)
    simp [hp, ← hsub]
  · exact Asymptotics.isBigO_of_le _ fun p ↦ by simp

end HasStrictFDerivAt

end
