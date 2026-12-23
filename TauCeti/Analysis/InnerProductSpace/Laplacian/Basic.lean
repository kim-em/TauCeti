/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# Calculus and geometric invariance of the Laplacian

Mathlib's {module}`Mathlib.Analysis.InnerProductSpace.Laplacian` records that the Laplacian
$`\Delta` commutes with _left_ composition by a continuous linear map or equivalence acting on the
_values_ of a function ({name}`ContDiffAt.laplacian_CLM_comp_left`,
{name (full := InnerProductSpace.laplacian_CLE_comp_left)}`laplacian_CLE_comp_left`). This file
supplies the complementary _right_ composition, acting on the _domain_ variable: the geometric
invariance of $`\Delta` under rigid motions and scalar homotheties of a Euclidean space: affine
isometry equivalences, with orthogonal changes of variable (linear isometry equivalences) and
translations as special cases, and affine homotheties with the expected quadratic scaling.

For an affine isometry equivalence $`e : E \simeq^{ai}_{\mathbb{R}} E'` and any $`f : E' \to F`,

$`\Delta (f \circ e) = (\Delta f) \circ e`.

In particular, for a linear isometry equivalence $`l : E \simeq^{li}_{\mathbb{R}} E'`,

$`\Delta (f \circ l) = (\Delta f) \circ l`,

and for a translation by $`a : E`,

$`\Delta (y \mapsto f(y + a)) = y \mapsto (\Delta f)(y + a)`.

Under a general continuous linear equivalence $`e : E \simeq^{L}_{\mathbb{R}} E'` the Laplacian is
no longer invariant: for an orthonormal basis $`b` of $`E`,
$`\Delta (f \circ e)(x) = \sum_i D^2 f(e(x))(e(b_i), e(b_i))`, a second-order operator with constant
coefficients applied to $`f`. For the map of an invertible square matrix $`T` on
{forward_lean}`EuclideanSpace ℝ ι`, the coefficient matrix of that operator is $`T T^T`.

All of these identities hold with _no_ differentiability hypothesis on $`f`, because the underlying
{name}`iteratedFDeriv` composition laws are unconditional (the iterated derivative is junk-valued
off the smooth locus, yet still transforms correctly under a linear change of variable). The
harmonic corollaries, where smoothness re-enters, live in the companion files
{module -checked}`TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry` and
{module -checked}`TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation`.

The file also records the characterization
{forward (full := TauCeti.laplacian_eq_traceL)}`laplacian_eq_traceL` of the Laplacian as the trace
{name}`TauCeti.traceL` of the second Fréchet derivative and the base second-derivative computation
{forward (full := TauCeti.laplacian_norm_sq)}`laplacian_norm_sq`
($`\Delta \|x\|^2 = 2 \cdot \dim E`), a reusable characteristic value of the Laplacian on the
squared norm, its chain-rule generalization {forward}`ContDiffAt.laplacian_comp_norm_sq` to radial
functions $`x \mapsto \rho(\|x\|^2)` and its product form
{forward}`ContDiffAt.laplacian_mul_comp_norm_sq`, the Leibniz rules
{forward}`ContDiffAt.laplacian_fun_mul` and {forward}`ContDiffAt.laplacian_fun_smul` for products
with a scalar function, the chain rule {forward}`ContDiffAt.laplacian_comp` for a real function of a
scalar function and its instance {forward}`ContDiffAt.laplacian_log` for the logarithm of a
nonvanishing function, the companion rule {forward}`ContDiffAt.laplacian_norm_sq` for the squared
norm of a vector-valued function, the commutation {forward}`ContDiffAt.laplacian_fderiv` of the
Laplacian with the derivative and its iterate {forward}`ContDiff.laplacian_iteratedFDeriv`, and the
locality statement {forward (full := TauCeti.tsupport_laplacian_subset)}`tsupport_laplacian_subset`
that $`\Delta f` vanishes wherever $`f` vanishes identically.

## Main declarations

* {forward}`TauCeti.laplacian_comp_affineIsometryEquiv_right`:
  $`\Delta (f \circ e) = (\Delta f) \circ e` for an affine isometry equivalence $`e`.
* {forward}`TauCeti.laplacian_comp_linearIsometryEquiv_right`:
  $`\Delta (f \circ l) = (\Delta f) \circ l` for an isometry $`l`.
* {forward}`TauCeti.laplacian_comp_continuousLinearEquiv_right_apply`: for a general continuous
  linear equivalence $`e`, $`\Delta (f \circ e)(x) = \sum_i D^2 f(e(x))(e(b_i), e(b_i))` along an
  orthonormal basis $`b`.
* {forward}`TauCeti.laplacian_comp_toEuclideanCLE_apply`: for an invertible matrix $`T`, the
  Laplacian of $`u \circ T` is the constant-coefficient operator with matrix $`T T^T` applied to
  $`u`.
* {forward}`TauCeti.laplacian_comp_ofLp_apply`: for a function $`f` on the sup-normed
  $`\iota \to \mathbb{R}` read on {forward_lean}`EuclideanSpace ℝ ι` through {name}`WithLp.ofLp`,
  the Laplacian is $`\sum_i \partial_i \partial_i f`.
* {forward}`TauCeti.laplacian_comp_add_right`: translation invariance of $`\Delta`.
* {forward}`TauCeti.laplacian_comp_sub_left`: invariance of $`\Delta` under the point reflection
  $`y \mapsto a - y`.
* {forward}`TauCeti.laplacian_comp_homothety_right`: $`\Delta` scales by $`c^2` under
  {name}`AffineMap.homothety` with center $`a` and ratio $`c`.
* {forward}`TauCeti.laplacian_comp_smul_right`: the origin-centered homothety special case.
* {forward}`TauCeti.laplacian_smul_comp_smul_right`: the rescaling $`c^{-2} f(c \cdot)` has
  Laplacian $`(\Delta f)(c \cdot)`.
* {forward}`TauCeti.laplacian_eq_traceL`: the Laplacian as the trace {name}`TauCeti.traceL` of the
  second Fréchet derivative ({name}`TauCeti.traceL` and its API live in
  {module}`TauCeti.Analysis.InnerProductSpace.Trace.Continuous`).
* {forward}`TauCeti.laplacian_eq_traceL_iteratedFDeriv`: the same trace, as a continuous linear map
  of the second iterated Fréchet derivative.
* {forward}`TauCeti.laplacian_fun_sum`, {forward}`TauCeti.laplacian_sum`: the Laplacian of a finite
  sum of $`C^2` functions is the sum of their Laplacians.
* {forward}`ContinuousLinearMap.laplacian`: the Laplacian of a continuous linear map vanishes.
* {forward}`TauCeti.norm_laplacian_le`, {forward}`TauCeti.norm_laplacian_sub_laplacian_le`: the
  Laplacian and its differences are bounded by $`\dim E` times the second derivative and its
  differences; {forward}`TauCeti.norm_laplacian_le_norm_iteratedFDeriv_two` states the first bound
  with the second iterated derivative.
* {forward}`ContDiffOn.continuousOn_laplacian`: the Laplacian of a $`C^2` function on an open set is
  continuous there, {forward}`ContDiffAt.continuousAt_laplacian` its pointwise form and
  {forward}`ContDiff.continuous_laplacian` its global form.
* {forward}`TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`: the Laplacian as the sum of the second
  directional derivatives along an orthonormal basis.
* {forward}`TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I`: its planar form
  in the orthonormal directions $`1` and $`I`.
* {forward}`OrthonormalBasis.norm_gradient_fderiv_sub_le_of_laplacian`: the gradient of
  $`\partial_{b_0} f` moves by at most $`|\Delta f(x) - \Delta f(y)| + 2 n D` when those of the $`n`
  other $`\partial_{b_i} f` move by at most $`D`.
* {forward}`ContDiffAt.laplacian_fderiv`, {forward}`ContDiff.laplacian_iteratedFDeriv`:
  $`\Delta (D f) = D (\Delta f)` and $`\Delta (D^n f) = D^n (\Delta f)`.
* {forward}`TauCeti.laplacian_norm_sq`: $`\Delta (x \mapsto \|x\|^2)(x) = 2 \cdot \dim E`, the
  Laplacian of the squared norm.
* {forward}`TauCeti.laplacian_norm_sub_sq`: its translate,
  $`\Delta (x \mapsto \|x - c\|^2)(x) = 2 \cdot \dim E`.
* {forward}`ContDiffAt.laplacian_comp_norm_sq`: the Laplacian of a radial function
  $`x \mapsto \rho (\|x\|^2)` is $`4 \|x\|^2 \rho''(\|x\|^2) + 2 (\dim E) \rho'(\|x\|^2)`.
* {forward}`ContDiffAt.laplacian_mul_comp_norm_sq`: the Laplacian of a product $`h(x) \rho(\|x\|^2)`
  of a scalar function and a radial function.
* {forward}`ContDiff.laplacian`: the Laplacian loses two derivatives at every regularity order.
* {forward}`ContDiffAt.laplacian_fun_mul_complex`: the planar product rule in directions $`1` and
  $`I`, for functions with values in a normed commutative $`\mathbb{R}`-algebra such as
  $`\mathbb{R}` or $`\mathbb{C}`.
* {forward}`ContDiffAt.laplacian_fun_mul`: the Leibniz rule
  $`\Delta (f g) = f \Delta g + 2 \langle \nabla f, \nabla g \rangle + g \Delta f`.
* {forward}`ContDiffAt.laplacian_comp`: the chain rule
  $`\Delta (F \circ q) = F''(q) \|\nabla q\|^2 + F'(q) \Delta q` for a real function $`F` of a
  scalar function $`q`.
* {forward}`ContDiffAt.laplacian_log`: $`\Delta (\log s) = \Delta s / s - \|\nabla s\|^2 / s^2` for
  a nonvanishing scalar function $`s`.
* {forward}`ContDiffAt.laplacian_fun_smul`: its vector-valued form
  $`\Delta (f \bullet g) = f \bullet \Delta g + 2 Dg(\nabla f) + \Delta f \bullet g`.
* {forward}`ContDiffAt.laplacian_norm_sq`: the Laplacian of a squared norm,
  $`\Delta \|f\|^2 = 2 \sum_i \|Df(b_i)\|^2 + 2 \langle f, \Delta f \rangle` for an orthonormal
  basis $`b`.
* {forward}`TauCeti.tsupport_laplacian_subset`:
  $`\operatorname{tsupport}(\Delta(f)) \subseteq \operatorname{tsupport}(f)`.
* {forward}`TauCeti.laplacian_of_notMem_tsupport`: the Laplacian vanishes off the topological
  support.
* {forward}`HasCompactSupport.laplacian`: the Laplacian of a compactly supported function is
  compactly supported.
-/

public section

namespace TauCeti

open Filter InnerProductSpace Laplacian Topology

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian of a function is the trace of its second Fréchet derivative, expressed as the
continuous linear map {name}`traceL` of {lean}`fderiv ℝ (fderiv ℝ f) x`. -/
theorem laplacian_eq_traceL (f : E → F) (x : E) :
    Δ f x = traceL (fderiv ℝ (fderiv ℝ f) x) := by
  rw [ContinuousLinearMap.traceL_apply, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The Laplacian of a function is the trace of its second iterated Fréchet derivative, expressed
as a continuous linear map of {lean}`iteratedFDeriv ℝ 2 f x` in the standard orthonormal basis. -/
theorem laplacian_eq_traceL_iteratedFDeriv (f : E → F) (x : E) :
    Δ f x = (∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]) (iteratedFDeriv ℝ 2 f x) := by
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- The Laplacian at {lean}`x` of a finite sum of functions that are $`C^2` at {lean}`x` is the sum
of their Laplacians. -/
theorem laplacian_fun_sum {ι : Type*} {s : Finset ι} {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Δ (f i) x := by
  simp only [laplacian_eq_traceL_iteratedFDeriv, iteratedFDeriv_fun_sum_apply hf, map_sum]

/-- The Laplacian of a finite sum, point-free form of {name}`TauCeti.laplacian_fun_sum`. -/
theorem laplacian_sum {ι : Type*} {s : Finset ι} {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (∑ i ∈ s, f i) x = ∑ i ∈ s, Δ (f i) x := by
  rw [Finset.sum_fn]
  exact laplacian_fun_sum hf

/-- The Laplacian of a continuous linear map vanishes: its derivative is constant. -/
@[simp]
theorem _root_.ContinuousLinearMap.laplacian (L : E →L[ℝ] F) : Δ (L : E → F) = 0 := by
  funext x
  rw [laplacian_eq_traceL, show fderiv ℝ (L : E → F) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  simp

/-- The Laplacian is bounded by the dimension times the second Fréchet derivative:
$`\|\Delta f(x)\| \le \dim E \cdot \|D^2 f(x)\|`. -/
theorem norm_laplacian_le (f : E → F) (x : E) :
    ‖Δ f x‖ ≤ Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [laplacian_eq_traceL]
  exact ContinuousLinearMap.norm_traceL_apply_le _

/-- The Laplacian is bounded by the dimension times the second iterated Fréchet derivative:
$`\|\Delta f(x)\| \le \dim E \cdot \|\operatorname{iteratedFDeriv}(\mathbb{R}, 2, f, x)\|`. -/
theorem norm_laplacian_le_norm_iteratedFDeriv_two (f : E → F) (x : E) :
    ‖Δ f x‖ ≤ Module.finrank ℝ E * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  exact norm_laplacian_le f x

/-- Differences of the Laplacian are bounded by the dimension times the differences of the second
Fréchet derivative: $`\|\Delta f(x) - \Delta f(y)\| \le \dim E \cdot \|D^2 f(x) - D^2 f(y)\|`. -/
theorem norm_laplacian_sub_laplacian_le (f : E → F) (x y : E) :
    ‖Δ f x - Δ f y‖ ≤
      Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  rw [laplacian_eq_traceL, laplacian_eq_traceL, ← map_sub]
  exact ContinuousLinearMap.norm_traceL_apply_le _

/-- The Laplacian of a function of class $`C^2` on an open set is continuous there. -/
theorem _root_.ContDiffOn.continuousOn_laplacian {f : E → F} {s : Set E} (hf : ContDiffOn ℝ 2 f s)
    (hs : IsOpen s) : ContinuousOn (Δ f) s :=
  ((ContinuousLinearMap.continuous _).comp_continuousOn
    ((hf.fderiv_of_isOpen hs (by norm_num)).continuousOn_fderiv_of_isOpen hs le_rfl)).congr
    fun x _ => laplacian_eq_traceL f x

/-- The Laplacian of a function of class $`C^2` at a point is continuous at that point. -/
theorem _root_.ContDiffAt.continuousAt_laplacian {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (Δ f) x := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 hu
  exact ((hfu.mono hts).continuousOn_laplacian ht).continuousAt (ht.mem_nhds hxt)

/-- The Laplacian of a function of class $`C^2` is continuous. -/
theorem _root_.ContDiff.continuous_laplacian {f : E → F} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) :=
  continuousOn_univ.1 (hf.contDiffOn.continuousOn_laplacian isOpen_univ)

/-- The Laplacian loses two derivatives on every finite-dimensional real inner product
space. The order may be finite, smooth or analytic, and the values may be in any real normed
space. -/
theorem _root_.ContDiff.laplacian {n m : WithTop ℕ∞} {f : E → F}
    (hf : ContDiff ℝ n f) (hm : m + 2 ≤ n) : ContDiff ℝ m (Δ f) := by
  have hD1 : ContDiff ℝ (m + 1) (fderiv ℝ f) :=
    hf.fderiv_right (by convert hm using 1; norm_num [add_assoc])
  have hD : ContDiff ℝ m (fderiv ℝ (fderiv ℝ f)) := hD1.fderiv_right le_rfl
  have hΔ : Δ f = traceL ∘ fderiv ℝ (fderiv ℝ f) := funext (laplacian_eq_traceL f)
  rw [hΔ]
  exact traceL.contDiff.comp hD

/-- *The Laplacian in an orthonormal frame*: $`\Delta f(x) = \sum_i D^2 f(x)(v_i, v_i)` is the sum
of the second derivative of {lean}`f` at {lean}`x` on the pairs $`(v_i, v_i)` of an orthonormal
basis. -/
theorem laplacian_eq_sum_fderiv_fderiv_orthonormalBasis {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (v i) (v i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis f v, iteratedFDeriv_two_apply]

/-- The Laplacian is the sum of the second directional derivatives along an orthonormal basis: if
{lean}`fderiv ℝ f` is differentiable at {lean}`x`, then
$`\Delta f(x) = \sum_i \partial_{v_i} (\partial_{v_i} f)(x)`. -/
theorem laplacian_eq_sum_fderiv_fderiv_apply {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {f : E → F} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hf (differentiableAt_const _)]
  simp

open Gradient in
/-- *The normal second derivatives from the Laplacian.* For an orthonormal basis $`(b_i)` and a
function {lean}`u` that is $`C^2` near {lean}`x` and {lean}`y`, the gradient of the derivative of
{lean}`u` along $`b_0` moves from {lean}`x` to {lean}`y` by at most
$`|\Delta u(x) - \Delta u(y)| + 2 n D`, if the gradients of the derivatives along the remaining
{lean}`n` basis vectors move by at most {lean}`D`. The derivative along $`b_0` of
$`\partial_{b_i} u` is that of $`\partial_{b_0} u` along $`b_i`, and
$`\partial^2_{b_0} u = \Delta u - \sum_{i \ne 0} \partial^2_{b_i} u`. -/
theorem _root_.OrthonormalBasis.norm_gradient_fderiv_sub_le_of_laplacian {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) {u : E → ℝ} {x y : E} (hx : ContDiffAt ℝ 2 u x)
    (hy : ContDiffAt ℝ 2 u y) {D : ℝ}
    (htan : ∀ i : Fin n, ‖∇ (fun z => fderiv ℝ u z (b i.succ)) x -
      ∇ (fun z => fderiv ℝ u z (b i.succ)) y‖ ≤ D) :
    ‖∇ (fun z => fderiv ℝ u z (b 0)) x - ∇ (fun z => fderiv ℝ u z (b 0)) y‖ ≤
      |Δ u x - Δ u y| + 2 * n * D := by
  -- Coordinates of the gradient of `∂ᵥu` are second derivatives, which are symmetric.
  have hin : ∀ {z}, ContDiffAt ℝ 2 u z → ∀ v w : E,
      ⟪w, ∇ (fun y => fderiv ℝ u y v) z⟫_ℝ = fderiv ℝ (fderiv ℝ u) z w v := fun hz v w => by
    rw [real_inner_comm, inner_gradient_left, fderiv_clm_apply_const_apply
      ((hz.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  have hsymm : ∀ {z}, ContDiffAt ℝ 2 u z → ∀ v w : E,
      fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fderiv ℝ u) z w v :=
    fun hz v w => hz.isSymmSndFDerivAt (by simp) v w
  have hΔ : ∀ z, Δ u z = fderiv ℝ (fderiv ℝ u) z (b 0) (b 0) +
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) z (b i.succ) (b i.succ) := fun z => by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
    simp [Fin.sum_univ_succ, iteratedFDeriv_two_apply]
  set v := ∇ (fun z => fderiv ℝ u z (b 0)) x - ∇ (fun z => fderiv ℝ u z (b 0)) y
  -- The tangential coordinates of `v` are controlled by `D`.
  have hcoord : ∀ i : Fin n, |⟪b i.succ, v⟫_ℝ| ≤ D := fun i => by
    rw [inner_sub_right, hin hx, hin hy, hsymm hx, hsymm hy, ← hin hx, ← hin hy, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1, one_mul]; exact htan i)
  -- The normal coordinate comes from the equation.
  have hnormal : |⟪b 0, v⟫_ℝ| ≤ |Δ u x - Δ u y| + n * D := by
    have h : ⟪b 0, v⟫_ℝ = (Δ u x - Δ u y) - ∑ i : Fin n, ⟪b i.succ,
        ∇ (fun z => fderiv ℝ u z (b i.succ)) x - ∇ (fun z => fderiv ℝ u z (b i.succ)) y⟫_ℝ := by
      simp only [v, inner_sub_right, hin hx, hin hy, hΔ x, hΔ y, Finset.sum_sub_distrib]
      ring
    rw [h]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans ?_).trans_eq
      (b := ∑ _i : Fin n, D) (by simp)
    rw [b.orthonormal.1, one_mul]
    exact htan i
  calc ‖v‖ = ‖∑ j, ⟪b j, v⟫_ℝ • b j‖ := by rw [b.sum_repr' v]
    _ ≤ ∑ j, |⟪b j, v⟫_ℝ| := (norm_sum_le _ _).trans_eq (by simp [norm_smul, b.orthonormal.1])
    _ ≤ (|Δ u x - Δ u y| + n * D) + ∑ _i : Fin n, D := by
        rw [Fin.sum_univ_succ]
        exact add_le_add hnormal (Finset.sum_le_sum fun i _ => hcoord i)
    _ = |Δ u x - Δ u y| + 2 * n * D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

open Complex in
/-- The Laplacian on the complex plane is the sum of the second directional derivatives in the
orthonormal directions $`1` and {name}`I`, when {lean}`fderiv ℝ f` is differentiable at the point.
-/
theorem laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I {f : ℂ → F} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    Δ f z = fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ f w I) z I := by
  rw [laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI hf]
  simp [Fin.sum_univ_two]

/-- *The Laplacian commutes with the derivative.* For a map of class $`C^3` at {lean}`x`,
$`\Delta (D f)(x) = D (\Delta f)(x)`: both sides are traces of the third derivative, which is
symmetric. -/
theorem _root_.ContDiffAt.laplacian_fderiv {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    Δ (fderiv ℝ f) x = fderiv ℝ (Δ f) x := by
  let b := stdOrthonormalBasis ℝ E
  have hDf : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  -- The Laplacian of `f` is the trace of the second derivative.
  have hΔ : Δ f =ᶠ[𝓝 x] fun y ↦ ∑ i, fderiv ℝ (fderiv ℝ f) y (b i) (b i) :=
    .of_forall fun y ↦ by rw [laplacian_eq_traceL, ContinuousLinearMap.traceL_apply]
  ext v
  have hl : Δ (fderiv ℝ f) x v = Δ (fun y ↦ fderiv ℝ f y v) x :=
    (hDf.laplacian_CLM_comp_left (l := ContinuousLinearMap.apply ℝ F v)).symm
  rw [hl, laplacian_eq_traceL, ContinuousLinearMap.traceL_apply, hΔ.fderiv_eq,
    fderiv_sum_fderiv_fderiv_apply hf (by simp) b v]

/-- *The Laplacian commutes with iterated derivatives.* For a map of class $`C^{n+2}`,
$`\Delta (D^n f) = D^n (\Delta f)`. -/
theorem _root_.ContDiff.laplacian_iteratedFDeriv {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ (n + 2) f) : Δ (iteratedFDeriv ℝ n f) = iteratedFDeriv ℝ n (Δ f) := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    exact laplacian_CLE_comp_left
      (l := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv)
  | succ n ih =>
    have hf' : ContDiff ℝ (n + 2) f := hf.of_le (by norm_cast; omega)
    have h3 : ContDiff ℝ 3 (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    let Ψ := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) F).symm
    have hΨ := laplacian_CLE_comp_left (f := fderiv ℝ (iteratedFDeriv ℝ n f))
      (F := E →L[ℝ] E [×n]→L[ℝ] F) (G := E [×n + 1]→L[ℝ] F) (l := Ψ.toContinuousLinearEquiv)
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hΨ
    rw [hΨ]
    ext1 x
    simp only [Function.comp_apply]
    rw [h3.contDiffAt.laplacian_fderiv, ih hf']

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- Scalar dilation as a continuous linear equivalence. -/
private noncomputable abbrev smulLeftContinuousLinearEquiv (c : ℝ) (hc : c ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)

omit [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] in
/-- *The Laplacian after a linear change of variables.* For a continuous linear equivalence
{lean}`e : E ≃L[ℝ] E'` and an orthonormal basis {lean}`b` of {lean}`E`,
$`\Delta (f \circ e)(x) = \sum_i D^2 f(e(x))(e(b_i), e(b_i))`. No differentiability hypothesis is
needed. When {lean}`e` is an isometry, $`e(b)` is again an orthonormal basis and this is
$`(\Delta f) (e x)`; in general it is a second-order operator with constant coefficients applied to
{lean}`f`. -/
theorem laplacian_comp_continuousLinearEquiv_right_apply [NormedSpace ℝ E'] {ι : Type*}
    [Fintype ι] (e : E ≃L[ℝ] E') (b : OrthonormalBasis ι ℝ E) (f : E' → F) (x : E) :
    Δ (f ∘ e) x = ∑ i, iteratedFDeriv ℝ 2 f (e x) ![e (b i), e (b i)] := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e) b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := x) (Set.mem_univ _) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- *The Laplacian in the coordinates of $`\iota \to \mathbb{R}`.* For a function {lean}`f` on the
sup-normed space $`\iota \to \mathbb{R}`, read on Euclidean space through {name}`WithLp.ofLp`, the
Laplacian is the sum $`\sum_i \partial_i \partial_i f` of the second derivatives of {lean}`f` along
the coordinate vectors {name}`Pi.single` $`i` $`1`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_ofLp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → F)
    (x : EuclideanSpace ℝ ι) :
    Δ (fun y : EuclideanSpace ℝ ι => f y.ofLp) x =
      ∑ i, fderiv ℝ (fderiv ℝ f) x.ofLp (Pi.single i 1) (Pi.single i 1) := by
  have h := laplacian_comp_continuousLinearEquiv_right_apply
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ) (EuclideanSpace.basisFun ι ℝ) f x
  simpa [Function.comp_def, iteratedFDeriv_two_apply, PiLp.coe_continuousLinearEquiv,
    PiLp.ofLp_single] using h

open Matrix in
/-- *The Laplacian after a linear change of variables by a matrix.* For a square matrix {lean}`T`
with nonzero determinant,
$`\Delta (u \circ T)(y) = \sum_{i j} (T T^T)_{i j} \partial_i \partial_j u(T y)`: composing with
{lean}`T` turns the Laplacian into the constant-coefficient operator with coefficient matrix
$`T T^T`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_toEuclideanCLE_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (hT : T.det ≠ 0) (u : EuclideanSpace ℝ ι → F) (y : EuclideanSpace ℝ ι) :
    Δ (u ∘ T.toEuclideanCLE hT) y = ∑ i, ∑ j, (T * Tᵀ) i j •
      fderiv ℝ (fderiv ℝ u) (T.toEuclideanCLE hT y) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
  set e := T.toEuclideanCLE hT
  set b := EuclideanSpace.basisFun ι ℝ
  have hcol : ∀ k, e (b k) = ∑ i, T i k • b i := fun k => by
    ext i
    simp [e, b, Pi.single_apply]
  -- Expand `e bₖ = ∑ᵢ Tᵢₖ bᵢ` in both slots of the second derivative and resum over `k`.
  rw [laplacian_comp_continuousLinearEquiv_right_apply e b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcol, map_sum,
    map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_smul]
  simp only [b, EuclideanSpace.basisFun_apply]
  set H := fderiv ℝ (fderiv ℝ u) (e y)
  calc _ = ∑ k, ∑ c, ∑ a, (T a k * T c k) •
        H (EuclideanSpace.single c 1) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ c, ∑ k, ∑ a, (T a k * T c k) •
        H (EuclideanSpace.single c 1) (EuclideanSpace.single a 1) := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ k, (T a k * T c k) •
        H (EuclideanSpace.single c 1) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- *Geometric invariance of the Laplacian under isometries.* For a linear isometry
equivalence {lean}`l`, the Laplacian commutes with right composition by {lean}`l`:
{lean}`Δ (f ∘ l) = (Δ f) ∘ l`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_linearIsometryEquiv_right (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) :
    Δ (f ∘ l) = (Δ f) ∘ l := by
  ext x
  rw [Function.comp_apply, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv l,
    laplacian_comp_continuousLinearEquiv_right_apply _ (stdOrthonormalBasis ℝ E),
    laplacian_eq_iteratedFDeriv_orthonormalBasis f ((stdOrthonormalBasis ℝ E).map l)]
  simp [OrthonormalBasis.map_apply]

/-- *Translation invariance of the Laplacian.* Shifting the argument by a constant {lean}`a`
commutes with the Laplacian: {lean}`Δ (fun y ↦ f (y + a)) = fun y ↦ (Δ f) (y + a)`. No
differentiability hypothesis is needed. -/
theorem laplacian_comp_add_right (f : E → F) (a : E) :
    Δ (fun y ↦ f (y + a)) = fun y ↦ (Δ f) (y + a) := by
  ext x
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_comp_add_right']

/-- *Geometric invariance of the Laplacian under affine isometries.* For an affine isometry
equivalence {lean}`e`, the Laplacian commutes with right composition by {lean}`e`:
{lean}`Δ (f ∘ e) = (Δ f) ∘ e`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_affineIsometryEquiv_right (e : E ≃ᵃⁱ[ℝ] E') (f : E' → F) :
    Δ (f ∘ e) = (Δ f) ∘ e := by
  have hcomp : f ∘ e = (fun y ↦ f (y + e 0)) ∘ e.linearIsometryEquiv := by
    funext x
    have hx : e x = e.linearIsometryEquiv x + e 0 := by
      simpa using e.map_vadd (0 : E) x
    simp [Function.comp_apply, hx]
  rw [hcomp, laplacian_comp_linearIsometryEquiv_right e.linearIsometryEquiv
      (fun y ↦ f (y + e 0)),
    laplacian_comp_add_right f (e 0)]
  ext x
  have hx : e x = e.linearIsometryEquiv x + e 0 := by
    simpa using e.map_vadd (0 : E) x
  simp [Function.comp_apply, hx]

/-- *Invariance of the Laplacian under point reflections.* Reflecting the argument through a
point, $`y \mapsto a - y`, commutes with the Laplacian:
{lean}`Δ (fun y ↦ f (a - y)) = fun y ↦ (Δ f) (a - y)`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_sub_left (f : E → F) (a : E) :
    Δ (fun y ↦ f (a - y)) = fun y ↦ (Δ f) (a - y) :=
  laplacian_comp_affineIsometryEquiv_right (AffineIsometryEquiv.constVSub ℝ a) f

/-- *Scaling law for the Laplacian under origin-centered dilation.*

Right-composition by $`x \mapsto c \cdot x` multiplies the Laplacian by $`c^2`. The statement is
unconditional in {lean}`f`, matching Mathlib's unconditional definition of $`\Delta` through
iterated Fréchet derivatives. -/
theorem laplacian_comp_smul_right (c : ℝ) (f : E → F) :
    Δ (fun x ↦ f (c • x)) = fun x ↦ c ^ 2 • (Δ f) (c • x) := by
  by_cases hc : c = 0
  · subst c
    ext x
    simp
  · let l : E ≃L[ℝ] E := smulLeftContinuousLinearEquiv c hc
    have hfun : (fun x : E ↦ f (c • x)) = f ∘ l := by
      funext x
      simp [l, smulLeftContinuousLinearEquiv]
    rw [hfun]
    ext x
    simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ l)
      (stdOrthonormalBasis ℝ E), laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (stdOrthonormalBasis ℝ E), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hder :
        (iteratedFDeriv ℝ 2 (f ∘ l) x)
            ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i] =
          ((iteratedFDeriv ℝ 2 f (l x)).compContinuousLinearMap fun _ => (l : E →L[ℝ] E))
            ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i] := by
      have h := l.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (l x)) 2
      simpa [← iteratedFDerivWithin_univ, Set.preimage_univ] using
        congrArg
          (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F =>
            L ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]) h
    rw [hder]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hx : l x = c • x := by
      simp [l, smulLeftContinuousLinearEquiv]
    rw [hx]
    let M := iteratedFDeriv ℝ 2 f (c • x)
    let v : Fin 2 → E := ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]
    -- `compContinuousLinearMap_apply` exposes the two derivative directions as `fun j ↦ c • v j`;
    -- `map_smul_univ` then pulls the two scalar factors out of the bilinear map.
    change M (fun j => c • v j) = c ^ 2 • M v
    simpa [M, v, pow_two] using M.map_smul_univ (fun _ : Fin 2 => c) v

/-- *Scale-invariant rescaling.* The rescaling $`c^{-2} f(c \cdot)` of a function {lean}`f` that is
$`C^2` at $`c \cdot x` has Laplacian $`(\Delta f)(c \cdot x)` at {lean}`x`. -/
theorem laplacian_smul_comp_smul_right {f : E → F} {c : ℝ} (hc : c ≠ 0) {x : E}
    (hf : ContDiffAt ℝ 2 f (c • x)) :
    Δ ((c ^ 2)⁻¹ • fun y ↦ f (c • y)) x = Δ f (c • x) := by
  have hcomp : ContDiffAt ℝ 2 (fun y ↦ f (c • y)) x :=
    hf.comp x (contDiff_const_smul c).contDiffAt
  rw [laplacian_smul _ hcomp, laplacian_comp_smul_right, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]

/-- *Scaling law for the Laplacian under a homothety.*

Right-composition by {lean}`AffineMap.homothety a c` multiplies the Laplacian by $`c^2`. -/
theorem laplacian_comp_homothety_right (a : E) (c : ℝ) (f : E → F) :
    Δ (fun x ↦ f (AffineMap.homothety a c x)) =
      fun x ↦ c ^ 2 • (Δ f) (AffineMap.homothety a c x) := by
  have hfun : (fun x : E ↦ f (AffineMap.homothety a c x)) =
      fun x ↦ (fun z ↦ f (c • z + a)) (x + -a) := by
    funext x
    simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [hfun, laplacian_comp_add_right (fun z ↦ f (c • z + a)) (-a)]
  rw [laplacian_comp_smul_right c (fun z ↦ f (z + a))]
  rw [laplacian_comp_add_right f a]
  ext x
  simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_eq_add_neg, add_comm]

/-- The Laplacian of the squared norm on a finite-dimensional real inner product space is twice
the dimension. -/
@[simp]
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  rw [laplacian_eq_traceL, fderiv_fderiv_norm_sq, map_nsmul, traceL_innerSL, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- The Laplacian of the squared distance to a point {lean}`c` is twice the dimension, by
translation invariance of {name}`TauCeti.laplacian_norm_sq`. -/
@[simp]
theorem laplacian_norm_sub_sq (c x : E) :
    Δ (fun y : E => ‖y - c‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  simp only [sub_eq_add_neg]
  rw [congrFun (laplacian_comp_add_right (fun y : E => ‖y‖ ^ 2) (-c)) x, laplacian_norm_sq]

open Gradient in
/-- *The Leibniz rule for the Laplacian.* For scalar functions twice differentiable at {lean}`x`,
$`\Delta (f g) = f \Delta g + 2 \langle \nabla f, \nabla g \rangle + g \Delta f` at {lean}`x`. -/
theorem _root_.ContDiffAt.laplacian_fun_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x = f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ + g x * Δ f x := by
  -- Each diagonal Hessian entry of the product, by the second-order product rule.
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (fun y ↦ f y * g y) x ![v, v] =
      f x * iteratedFDeriv ℝ 2 g x ![v, v] + 2 * (fderiv ℝ f x v * fderiv ℝ g x v) +
        g x * iteratedFDeriv ℝ 2 f x ![v, v] := by
    intro v
    simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, fderiv_fderiv_fun_mul_apply hf hg]
    ring
  set b := stdOrthonormalBasis ℝ E
  -- The mixed first-order terms assemble into the inner product of the gradients.
  have hgrad : ⟪∇ f x, ∇ g x⟫_ℝ = ∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i) := by
    rw [← b.sum_inner_mul_inner (∇ f x) (∇ g x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x, hgrad]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

open Complex in
/-- The product rule on the complex plane, with the mixed gradient term expressed in the orthonormal
directions $`1` and {name}`I`, for functions with values in a normed commutative
$`\mathbb{R}`-algebra (such as $`\mathbb{R}` or $`\mathbb{C}`). Only twice differentiability at the
point is needed. -/
theorem _root_.ContDiffAt.laplacian_fun_mul_complex {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {f g : ℂ → 𝔸} {x : ℂ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x = f x * Δ g x + g x * Δ f x +
      2 * (fderiv ℝ f x 1 * fderiv ℝ g x 1 + fderiv ℝ f x I * fderiv ℝ g x I) := by
  -- Each diagonal Hessian entry of the product, by the second-order product rule.
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (fun y ↦ f y * g y) x ![v, v] =
      f x * iteratedFDeriv ℝ 2 g x ![v, v] + g x * iteratedFDeriv ℝ 2 f x ![v, v] +
        2 * (fderiv ℝ f x v * fderiv ℝ g x v) := by
    intro v
    simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, fderiv_fderiv_fun_mul_apply hf hg]
    ring
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, hterm]
  ring

open Filter Gradient Topology in
/-- *The chain rule for the Laplacian.* For a scalar function {lean}`q` twice differentiable at
{lean}`x` and a real function {lean}`F` twice differentiable at {lean}`q x`,
$`\Delta (F \circ q) = F''(q(x)) \|\nabla q\|^2 + F'(q(x)) \Delta q` at {lean}`x`. Only the
regularity of {lean}`F` at {lean}`q x` is used, so {lean}`F` may be singular elsewhere, as a
negative power is at the origin.
-/
theorem _root_.ContDiffAt.laplacian_comp {F : ℝ → ℝ} {q : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 F (q x)) (hq : ContDiffAt ℝ 2 q x) :
    Δ (F ∘ q) x = deriv (deriv F) (q x) * ‖∇ q x‖ ^ 2 + deriv F (q x) * Δ q x := by
  have hqd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q y :=
    (hq.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hFd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (q y) :=
    hq.continuousAt.eventually <|
      (hF.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hfd : fderiv ℝ (F ∘ q) =ᶠ[𝓝 x] fun y ↦ deriv F (q y) • fderiv ℝ q y := by
    filter_upwards [hqd, hFd] with y hqy hFy
    exact (hFy.hasDerivAt.comp_hasFDerivAt y hqy.hasFDerivAt).fderiv
  have hc : HasFDerivAt (fun y ↦ deriv F (q y)) (deriv (deriv F) (q x) • fderiv ℝ q x) x :=
    (((hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      ).comp_hasFDerivAt x hqd.self_of_nhds.hasFDerivAt
  have hq' : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Each diagonal Hessian entry of the composite, by differentiating the chain rule once more.
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (F ∘ q) x ![v, v] =
      deriv (deriv F) (q x) * fderiv ℝ q x v ^ 2 +
        deriv F (q x) * iteratedFDeriv ℝ 2 q x ![v, v] := by
    intro v
    rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, fderiv_fun_smul hc.differentiableAt hq',
      hc.fderiv, iteratedFDeriv_two_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  set b := stdOrthonormalBasis ℝ E
  -- The squared first-order terms assemble into the squared norm of the gradient.
  have hgrad : ‖∇ q x‖ ^ 2 = ∑ i, fderiv ℝ q x (b i) ^ 2 := by
    rw [← b.sum_sq_inner_left (∇ q x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis q b) x, hgrad]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

open Gradient in
/-- *The Laplacian of a radial function.* For a function $`\rho : \mathbb{R} \to \mathbb{R}` that is
$`C^2` at $`\|x\|^2`, the Laplacian of $`y \mapsto \rho (\|y\|^2)` at {lean}`x` is
$`4 \|x\|^2 \rho''(\|x\|^2) + 2 (\dim E) \rho'(\|x\|^2)`. Only the regularity of {lean}`ρ` at
$`\|x\|^2` is used, so {lean}`ρ` may be singular elsewhere. -/
@[simp]
theorem _root_.ContDiffAt.laplacian_comp_norm_sq {ρ : ℝ → ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2)) :
    Δ (fun y : E => ρ (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) +
        2 * (Module.finrank ℝ E : ℝ) * deriv ρ (‖x‖ ^ 2) := by
  have hgrad : ∇ (fun y : E => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    simpa only [sub_zero] using gradient_norm_sq_sub (0 : E) x
  have h := hρ.laplacian_comp (x := x) (q := fun y : E => ‖y‖ ^ 2)
    (contDiff_norm_sq ℝ).contDiffAt
  simp only [Function.comp_def] at h
  rw [h, hgrad, laplacian_norm_sq, norm_smul, Real.norm_two]
  ring

open Gradient in
/-- *The Laplacian of a function times a radial function.* For a scalar function {lean}`h` that is
$`C^2` at {lean}`x` and a function $`\rho : \mathbb{R} \to \mathbb{R}` that is $`C^2` at $`\|x\|^2`,
the Laplacian of $`y \mapsto h y \rho (\|y\|^2)` at {lean}`x` is
$`h (4 \|x\|^2 \rho'' + 2 (\dim E) \rho') + 4 \rho' Dh(x) x + \rho \Delta h`, with {lean}`ρ`,
$`\rho'`, $`\rho''` evaluated at $`\|x\|^2`. When {lean}`h` is harmonic and homogeneous of degree
$`k`, so that $`Dh(x) x = k h(x)`, this is $`h (4 \|x\|^2 \rho'' + (2 \dim E + 4 k) \rho')`. -/
theorem _root_.ContDiffAt.laplacian_mul_comp_norm_sq {h : E → ℝ} {ρ : ℝ → ℝ} {x : E}
    (hh : ContDiffAt ℝ 2 h x) (hρ : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2)) :
    Δ (fun y : E ↦ h y * ρ (‖y‖ ^ 2)) x =
      h x * (4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) +
          2 * (Module.finrank ℝ E : ℝ) * deriv ρ (‖x‖ ^ 2)) +
        4 * deriv ρ (‖x‖ ^ 2) * fderiv ℝ h x x + ρ (‖x‖ ^ 2) * Δ h x := by
  have hR : ContDiffAt ℝ 2 (fun y : E ↦ ρ (‖y‖ ^ 2)) x :=
    hρ.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hRd : HasFDerivAt (fun y : E ↦ ρ (‖y‖ ^ 2)) (deriv ρ (‖x‖ ^ 2) • (2 : ℝ) • innerSL ℝ x)
      x := by
    have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [← ofNat_smul_eq_nsmul ℝ 2] at hn
    exact (hρ.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt x hn
  -- The cross term `2 ⟪∇h, ∇(ρ ∘ ‖·‖²)⟫ = 4 ρ' ⟪∇h, x⟫`.
  have hinner : ⟪∇ h x, ∇ (fun y : E ↦ ρ (‖y‖ ^ 2)) x⟫_ℝ =
      2 * deriv ρ (‖x‖ ^ 2) * fderiv ℝ h x x := by
    rw [real_inner_comm, inner_gradient_left, hRd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm, inner_gradient_left]
    ring
  rw [hh.laplacian_fun_mul hR, hρ.laplacian_comp_norm_sq, hinner]
  ring

open Gradient in
/-- *The Laplacian of a logarithm.* For a scalar function {lean}`s` twice differentiable at
{lean}`x` with {lean}`s x ≠ 0`, $`\Delta (\log s) = \Delta s / s - \|\nabla s\|^2 / s^2` at
{lean}`x`. -/
theorem _root_.ContDiffAt.laplacian_log {s : E → ℝ} {x : E} (hs : ContDiffAt ℝ 2 s x)
    (hs0 : s x ≠ 0) :
    Δ (fun y ↦ Real.log (s y)) x = Δ s x / s x - ‖∇ s x‖ ^ 2 / s x ^ 2 := by
  have h := (Real.contDiffAt_log.mpr hs0).laplacian_comp hs
  rw [Real.deriv_log', deriv_inv, Function.comp_def] at h
  rw [h]
  field_simp
  ring

open Gradient in
/-- *The Leibniz rule for the Laplacian*, vector-valued form. For a scalar function {lean}`f` and a
vector-valued function {lean}`g`, both twice differentiable at {lean}`x`,
$`\Delta (f \bullet g) = f \bullet \Delta g + 2 \bullet Dg(\nabla f) + \Delta f \bullet g` at
{lean}`x`. -/
theorem _root_.ContDiffAt.laplacian_fun_smul {f : E → ℝ} {g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y • g y) x = f x • Δ g x + (2 : ℝ) • fderiv ℝ g x (∇ f x) + Δ f x • g x := by
  -- Test both sides against continuous linear functionals, reducing to the scalar rule.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  have hℓg : ContDiffAt ℝ 2 (ℓ ∘ g) x := ℓ.contDiff.contDiffAt.comp x hg
  have hcomp : ⇑ℓ ∘ (fun y ↦ f y • g y) = fun y ↦ f y * (ℓ ∘ g) y := by
    funext y
    simp
  have hd : fderiv ℝ (ℓ ∘ g) x = ℓ.comp (fderiv ℝ g x) :=
    (ℓ.hasFDerivAt.comp x (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hfg : ContDiffAt ℝ 2 (fun y ↦ f y • g y) x := hf.smul hg
  have h := hfg.laplacian_CLM_comp_left (l := ℓ)
  rw [hcomp, hf.laplacian_fun_mul hℓg, hg.laplacian_CLM_comp_left, inner_gradient_right,
    conj_trivial, hd] at h
  rw [← Function.comp_apply (f := ℓ), ← h]
  simp only [Function.comp_apply, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
  ring

open Topology in
/-- *The Laplacian of a squared norm.* For a function {lean}`f` with values in a real inner product
space, twice differentiable at {lean}`x`, and any orthonormal basis {lean}`b` of {lean}`E`,
$`\Delta \|f\|^2 = 2 \sum_i \|Df(b_i)\|^2 + 2 \langle f, \Delta f \rangle` at {lean}`x`. The first
term does not depend on {lean}`b`: it is twice the squared Hilbert--Schmidt norm of $`Df(x)`. -/
theorem _root_.ContDiffAt.laplacian_norm_sq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {f : E → G} {x : E} (hf : ContDiffAt ℝ 2 f x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    Δ (fun y ↦ ‖f y‖ ^ 2) x = 2 * ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2 + 2 * ⟪f x, Δ f x⟫_ℝ := by
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hw : DifferentiableAt ℝ (fderiv ℝ fun y ↦ ‖f y‖ ^ 2) x :=
    ((hf.norm_sq ℝ).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Each diagonal Hessian entry, by differentiating `D ‖f‖² · v = 2 ⟪f, Df v⟫` once more.
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (fun y ↦ ‖f y‖ ^ 2) x ![v, v] =
      2 * ‖fderiv ℝ f x v‖ ^ 2 + 2 * ⟪f x, iteratedFDeriv ℝ 2 f x ![v, v]⟫_ℝ := by
    intro v
    have hd : (fun y ↦ fderiv ℝ (fun y ↦ ‖f y‖ ^ 2) y v) =ᶠ[𝓝 x]
        fun y ↦ 2 * ⟪f y, fderiv ℝ f y v⟫_ℝ := by
      filter_upwards [hfd] with y hy
      rw [hy.hasFDerivAt.norm_sq.fderiv]
      simp
    have hv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x :=
      hf'.clm_apply (differentiableAt_const v)
    have hsnd : fderiv ℝ (fderiv ℝ fun y ↦ ‖f y‖ ^ 2) x v v =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun y ↦ ‖f y‖ ^ 2) y v) x v := by
      rw [fderiv_clm_apply hw (differentiableAt_const v)]
      simp
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hsnd, hd.fderiv_eq, fderiv_const_mul (hfd.self_of_nhds.inner ℝ hv), smul_apply,
      fderiv_inner_apply ℝ hfd.self_of_nhds hv, fderiv_clm_apply hf' (differentiableAt_const v)]
    simp
    ring
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, inner_sum]

open Topology in
/-- The Laplacian vanishes wherever the function vanishes identically: $`\Delta` is local. -/
theorem tsupport_laplacian_subset (f : E → F) : tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra hxf
  have h0 : Δ f =ᶠ[𝓝 x] Δ (fun _ : E => (0 : F)) :=
    laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hxf)
  exact hx (by simpa using h0.eq_of_nhds)

/-- The Laplacian vanishes off the topological support of the function. -/
@[simp]
theorem laplacian_of_notMem_tsupport {f : E → F} {x : E} (h : x ∉ tsupport f) : Δ f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' ↦ h (tsupport_laplacian_subset f h')

/-- The Laplacian of a function with compact support has compact support. -/
theorem _root_.HasCompactSupport.laplacian {f : E → F} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  hf.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset f))

end TauCeti
