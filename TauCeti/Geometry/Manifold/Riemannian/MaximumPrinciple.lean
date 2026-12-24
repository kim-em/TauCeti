/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Otis Chodosh, Giada Franz
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximum principle for the Laplace–Beltrami operator

On a finite-dimensional Riemannian manifold, this file proves the pointwise sign tests for the
Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}` and contact
comparisons at interior points. The pointwise Hessian second-derivative tests are in
{module}`TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest`.

At an interior local maximum of a $`C^2` function, $`\Delta` is nonpositive; at an interior local
minimum, it is nonnegative. The pointwise sign tests and contact comparisons require only
interiority at the point in question.

On a compact boundaryless manifold, evaluating at a maximum of $`u - v` gives the comparison
principle: if $`h(x, \cdot)` is strictly increasing for every $`x`, a subsolution
$`h(x, u) \le \Delta u` lies below a supersolution $`\Delta v \le h(x, v)`. In particular a
semilinear equation $`\Delta u = h(x, u)` with strictly increasing nonlinearity has at most one
$`C^2` solution. This is the uniqueness mechanism for the curvature equation of conformal metrics on
closed surfaces.

Let $`K` be a compact subset of a boundaryless Riemannian manifold. Its _boundary part_
$`K \setminus \operatorname{interior}(K)` plays the role of the boundary of a domain. This file
proves the classical weak maximum principle on $`K` for the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \circ \operatorname{grad}`. If $`\Delta w > 0` on the interior of
$`K`, then $`w` attains its maximum over $`K` at a point of
$`K \setminus \operatorname{interior}(K)`, because at an interior maximum the Laplacian is
nonpositive. If moreover $`\Delta u \ge 0` on the interior of $`K`, then the same holds for
$`u + \varepsilon w` for every $`\varepsilon > 0`, and letting $`\varepsilon \to 0` shows that $`u`
is bounded on $`K` by its bounds on $`K \setminus \operatorname{interior}(K)`. In Euclidean space
$`w = |x|^2` is such a strict subsolution; on a general manifold one has to be supplied. The dual
minimum principles give boundary minima for negative Laplacian and lower bounds for superharmonic
functions, using the same strictly subharmonic barrier.

The second-derivative test also applies to functions that are only lower semicontinuous, through
smooth barriers. Two $`C^2` functions $`f \le g` touching at $`x` satisfy
$`\Delta f x \le \Delta g x`. Hence, if a lower semicontinuous $`\mu` has at each point where
$`\mu < m` a $`C^2` upper barrier $`f \ge \mu`, touching $`\mu` there, with $`\Delta f < 0`, then
$`\mu \ge m` on a compact manifold: at a minimum of $`\mu` the constant function touches $`f` from
below. The main example is the pointwise least value $`\mu y` of a family of $`C^2` functions
$`q(y)` on a set $`S`, for instance the least eigenvalue of a field of symmetric bilinear forms,
where $`q(y, v) = B(y, v, v)` and $`S` is the unit sphere. Any member $`q \cdot v` of the family
attaining the least value at $`y` is an upper barrier there, so the maximum principle only needs
$`\Delta (q \cdot v)` at the minimizing $`v`, the unit eigenvectors of the least eigenvalue, and no
differentiability of $`\mu`, which fails where eigenvalues cross. This is Hamilton's maximum
principle for symmetric tensors, in the form used by Taubes for the Hermitian part of the curvature
of large-parameter Seiberg–Witten solutions.

## Main results

* {forward}`TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax`,
  {forward}`TauCeti.Manifold.laplaceBeltrami_nonneg_of_isLocalMin`: the sign of $`\Delta` at local
  extrema.
* {forward}`TauCeti.Manifold.hessian_self_le_of_eventuallyLE_of_eq`: a function touching another
  from above has larger diagonal Hessian at contact.
* {forward}`TauCeti.Manifold.laplaceBeltrami_add_mul_nonpos_of_isLocalMax`:
  $`\Delta f + k \Delta g \le 0` at a local maximum of $`f + k g`.
* {forward}`TauCeti.Manifold.exists_forall_ge_and_laplaceBeltrami_nonpos`,
  {forward}`TauCeti.Manifold.exists_forall_le_and_laplaceBeltrami_nonneg`: on a compact manifold a
  $`C^2` function attains its maximum at a point where $`\Delta` is nonpositive, and its minimum at
  a point where $`\Delta` is nonnegative.
* {forward}`TauCeti.Manifold.laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE`: touching $`C^2`
  functions $`f \le g` satisfy $`\Delta f \le \Delta g` at the contact point.
* {forward}`TauCeti.Manifold.le_of_forall_exists_laplaceBeltrami_neg`: the maximum principle for a
  lower semicontinuous function with smooth upper barriers of negative Laplacian.
* {forward}`TauCeti.Manifold.le_of_isLeast_of_laplaceBeltrami_neg`: the maximum principle for the
  least value of a family of $`C^2` functions, tested only at the minimizers.
* {forward}`TauCeti.Manifold.forall_le_apply_self_of_laplaceBeltrami_neg`: Hamilton's maximum
  principle $`B \ge -C g` for a field of bilinear forms, tested only at the minimizing unit vectors.
* {forward}`TauCeti.Manifold.le_of_le_laplaceBeltrami_of_laplaceBeltrami_le`: the comparison
  principle.
* {forward}`TauCeti.Manifold.le_max_div_zero_of_mul_sq_sub_mul_le_laplaceBeltrami`: the bound
  $`u \le \max (b / a) 0` for a subsolution of $`a u^2 - b u \le \Delta u` with $`a > 0`.
* {forward}`TauCeti.Manifold.exists_mem_sdiff_interior_isMaxOn_of_laplaceBeltrami_pos`: a function
  with positive Laplacian on the interior of a nonempty compact set $`K` attains its maximum over
  $`K` on $`K \setminus \operatorname{interior}(K)`.
* {forward}`TauCeti.Manifold.exists_mem_sdiff_interior_isMinOn_of_laplaceBeltrami_neg`: a function
  with negative Laplacian on the interior of a nonempty compact set $`K` attains its minimum over
  $`K` on $`K \setminus \operatorname{interior}(K)`.
* {forward}`TauCeti.Manifold.nonpos_of_forall_mem_sdiff_interior_nonpos_of_laplaceBeltrami_nonpos_imp_neg`:
  a function on a compact set $`K` which is nonpositive on
  $`K \setminus \operatorname{interior}(K)`, and negative at every interior point where its
  Laplacian is nonpositive, is nonpositive on $`K`.
* {forward}`TauCeti.Manifold.le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_interior_le`:
  the weak maximum principle for subharmonic functions, in the presence of a strict subsolution.
* {forward}`TauCeti.Manifold.ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_interior_ge`:
  the weak minimum principle for superharmonic functions, in the presence of a strict subsolution.

## References

* Otis Chodosh's formalization in
  [riccardobrasca/ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory),
  [ForTauCeti/Geometry/Manifold/Riemannian/Hessian/Contact.lean](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/d540eafdb38a37ee49e7298d601131ceaa207ced/ForTauCeti/Geometry/Manifold/Riemannian/Hessian/Contact.lean),
  revision
  [d540eafdb38a37ee49e7298d601131ceaa207ced](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/d540eafdb38a37ee49e7298d601131ceaa207ced),
  for the upper-contact comparisons.
* Giada Franz's formalization in
  [riccardobrasca/ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory),
  [ForTauCeti/Geometry/Manifold/Riemannian/MaximumPrinciple/Compact.lean](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/dce3b2954b2845d2a9609395ece4cf0910cd1694/ForTauCeti/Geometry/Manifold/Riemannian/MaximumPrinciple/Compact.lean),
  revision
  [dce3b2954b2845d2a9609395ece4cf0910cd1694](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/dce3b2954b2845d2a9609395ece4cf0910cd1694)
  (Apache 2.0), for the compact-set results.
* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer, 2001, Chapter 3, especially Theorem 3.1 (the classical weak maximum principle).
* J. L. Kazdan and F. W. Warner, _Curvature functions for compact 2-manifolds_, Ann. of Math. 99
  (1974), 14–47 (comparison of sub- and supersolutions on a compact manifold).
* R. S. Hamilton, _Four-manifolds with positive curvature operator_, J. Differential Geom. 24
  (1986), 153–179, Section 4 (the maximum principle for symmetric tensors).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x : M}

/-- At an interior local maximum of a $`C^2` function on a Riemannian manifold, the Laplace–Beltrami
operator $`\Delta = \operatorname{div} \circ \operatorname{grad}` is nonpositive. -/
theorem laplaceBeltrami_nonpos_of_isLocalMax (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax f x) : laplaceBeltrami I f x ≤ 0 := by
  rw [laplaceBeltrami_eq_sum_hessian I f x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonpos fun i _ ↦
    hessian_self_nonpos_of_isLocalMax hf hx hmax _

/-- At a local maximum of $`f + k g`, with {lean}`f` and {lean}`g` both $`C^2`, at an interior point
of a Riemannian manifold, $`\Delta f + k \Delta g \le 0`. -/
theorem laplaceBeltrami_add_mul_nonpos_of_isLocalMax {g : M → ℝ} {k : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax (fun y ↦ f y + k * g y) x) :
    laplaceBeltrami I f x + k * laplaceBeltrami I g x ≤ 0 := by
  have hkg : ContMDiffAt I 𝓘(ℝ) 2 (k • g) x := by
    simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using contMDiffAt_const.mul hg
  -- The pointwise function `y ↦ f y + k * g y` is `f + k • g`.
  have hfg : (fun y ↦ f y + k * g y) = f + k • g := rfl
  have hΔ := laplaceBeltrami_nonpos_of_isLocalMax (hf.add hkg) hx (hfg ▸ hmax)
  rwa [laplaceBeltrami_add_of_contMDiffAt I hf hkg,
    laplaceBeltrami_smul_of_contMDiffAt I k hg] at hΔ

/-- At an interior local minimum of a $`C^2` function on a Riemannian manifold, the Laplace–Beltrami
operator $`\Delta = \operatorname{div} \circ \operatorname{grad}` is nonnegative. -/
theorem laplaceBeltrami_nonneg_of_isLocalMin (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hmin : IsLocalMin f x) : 0 ≤ laplaceBeltrami I f x := by
  rw [laplaceBeltrami_eq_sum_hessian I f x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun i _ ↦
    hessian_self_nonneg_of_isLocalMin hf hx hmin _

/-- If {lean}`g` touches {lean}`f` from above at an interior point, its diagonal Hessian there is
larger. -/
theorem hessian_self_le_of_eventuallyLE_of_eq {g : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hx : I.IsInteriorPoint x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ g y)
    (heq : f x = g x) (v : TangentSpace I x) : hessian I f x v v ≤ hessian I g x v v := by
  have hmin : IsLocalMin (g - f) x := by
    filter_upwards [hle] with y hy
    simpa only [Pi.sub_apply, ← heq, sub_self] using sub_nonneg.mpr hy
  have hh : 0 ≤ hessian I (g - f) x v v :=
    hessian_self_nonneg_of_isLocalMin (hg.sub hf) hx hmin v
  rw [I.hessian_sub_of_mdifferentiableAt_mgradient (f := g) (g := f)
    (hg.eventually_mdifferentiableAt two_ne_zero) (hf.eventually_mdifferentiableAt two_ne_zero)
    (mdifferentiableAt_mgradient hg) (mdifferentiableAt_mgradient hf)] at hh
  exact sub_nonneg.mp hh

/-- On a compact boundaryless Riemannian manifold, a $`C^2` function attains its maximum at a point
where its Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}` is
nonpositive. -/
theorem exists_forall_ge_and_laplaceBeltrami_nonpos [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) : ∃ x₀, (∀ y, f y ≤ f x₀) ∧ laplaceBeltrami I f x₀ ≤ 0 := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
  exact ⟨x₀, fun y ↦ hx₀ (Set.mem_univ y),
    laplaceBeltrami_nonpos_of_isLocalMax hf.contMDiffAt BoundarylessManifold.isInteriorPoint
      (hx₀.isLocalMax Filter.univ_mem)⟩

/-- On a compact boundaryless Riemannian manifold, a $`C^2` function attains its minimum at a point
where its Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}` is
nonnegative. -/
theorem exists_forall_le_and_laplaceBeltrami_nonneg [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) : ∃ x₀, (∀ y, f x₀ ≤ f y) ∧ 0 ≤ laplaceBeltrami I f x₀ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuous.continuousOn
  exact ⟨x₀, fun y ↦ hx₀ (Set.mem_univ y),
    laplaceBeltrami_nonneg_of_isLocalMin hf.contMDiffAt BoundarylessManifold.isInteriorPoint
      (hx₀.isLocalMin Filter.univ_mem)⟩

/-- *Touching functions are ordered by their Laplacians.* If $`f \le g` near {lean}`x` and
{lean}`f x = g x`, with {lean}`f` and {lean}`g` both $`C^2` at the interior point {lean}`x` of a
Riemannian manifold, then $`\Delta f x \le \Delta g x`. Neither function needs to be $`C^2` away
from {lean}`x`; for instance {lean}`g` may be a smooth upper barrier for a function $`\mu` that is
not differentiable, touching it at {lean}`x`, and {lean}`f` a test function touching $`\mu` from
below. -/
theorem laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE {g : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hx : I.IsInteriorPoint x)
    (hle : f ≤ᶠ[𝓝 x] g)
    (heq : f x = g x) : laplaceBeltrami I f x ≤ laplaceBeltrami I g x := by
  -- `f - g` has a local maximum, of value `0`, at `x`.
  have hΔ := laplaceBeltrami_add_mul_nonpos_of_isLocalMax (k := -1) hf hg hx (by
    filter_upwards [hle] with y hy
    rw [heq]
    linarith)
  linarith

variable [I.Boundaryless]

/-- *The maximum principle for functions with smooth upper barriers.* On a compact boundaryless
Riemannian manifold, let {lean}`μ` be a lower semicontinuous function, not necessarily continuous or
differentiable. Suppose that at every point {lean}`y` where {lean}`μ y < m` there is a function
$`f`, $`C^2` at {lean}`y`, with $`\mu \le f` near {lean}`y`, $`f y = \mu y` and $`\Delta f y < 0`.
Then $`m \le \mu` everywhere.

This applies to the pointwise least value {lean}`μ` of a family of smooth functions, such as the
least eigenvalue of a field of symmetric bilinear forms, which is not differentiable where
eigenvalues cross; a member of the family attaining the least value at {lean}`y` is an upper barrier
({forward}`TauCeti.Manifold.le_of_isLeast_of_laplaceBeltrami_neg`). -/
theorem le_of_forall_exists_laplaceBeltrami_neg [CompactSpace M] {μ : M → ℝ} {m : ℝ}
    (hμ : LowerSemicontinuous μ)
    (h : ∀ y, μ y < m → ∃ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 f y ∧ μ ≤ᶠ[𝓝 y] f ∧ f y = μ y ∧
      laplaceBeltrami I f y < 0)
    (y : M) : m ≤ μ y := by
  obtain ⟨x₀, -, hx₀⟩ :=
    (hμ.lowerSemicontinuousOn _).exists_isMinOn ⟨y, Set.mem_univ y⟩ isCompact_univ
  refine le_trans ?_ (hx₀ (Set.mem_univ y))
  by_contra! hlt
  obtain ⟨f, hf, hle, heq, hΔ⟩ := h x₀ hlt
  -- The constant `μ x₀` touches the barrier `f` from below at the minimum `x₀` of `μ`.
  have hconst : (fun _ ↦ μ x₀) ≤ᶠ[𝓝 x₀] f := by
    filter_upwards [hle] with z hz
    exact (hx₀ (Set.mem_univ z)).trans hz
  have hΔ₀ := laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE contMDiffAt_const hf
    BoundarylessManifold.isInteriorPoint hconst heq.symm
  rw [laplaceBeltrami_const] at hΔ₀
  linarith

/-- *The maximum principle for a least value.* On a compact boundaryless Riemannian manifold, let
{lean}`μ y` be the least value of the function {lean}`q y` on a set {lean}`S`, for every {lean}`y`,
and let {lean}`μ` be lower semicontinuous. Suppose that at every point {lean}`y` with
{lean}`μ y < m`, and for every $`v \in S` attaining the least value there, the function
$`z \mapsto q z v` is $`C^2` at {lean}`y` with $`\Delta (q \cdot v) y < 0`. Then $`m \le \mu`
everywhere.

For a field of symmetric bilinear forms $`B` on a fixed inner product space, with
$`q(y, v) = B(y, v, v)` and {lean}`S` the unit sphere, {lean}`μ` is the least eigenvalue of $`B` and
the hypothesis concerns its unit eigenvectors: no differentiability of {lean}`μ` across eigenvalue
crossings is used. -/
theorem le_of_isLeast_of_laplaceBeltrami_neg [CompactSpace M] {ι : Type*} {q : M → ι → ℝ}
    {S : Set ι} {μ : M → ℝ} {m : ℝ} (hμ : ∀ y, IsLeast (q y '' S) (μ y))
    (hμc : LowerSemicontinuous μ)
    (hq : ∀ y, ∀ v ∈ S, q y v = μ y → μ y < m → ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ q z v) y)
    (hΔ : ∀ y, ∀ v ∈ S, q y v = μ y → μ y < m → laplaceBeltrami I (fun z ↦ q z v) y < 0)
    (y : M) : m ≤ μ y := by
  refine le_of_forall_exists_laplaceBeltrami_neg (I := I) hμc (fun x hx ↦ ?_) y
  obtain ⟨v, hv, hvx⟩ := (hμ x).1
  exact ⟨fun z ↦ q z v, hq x v hv hvx hx,
    Eventually.of_forall fun z ↦ (hμ z).2 (Set.mem_image_of_mem _ hv), hvx, hΔ x v hv hvx hx⟩

/-- *Hamilton's maximum principle for a field of bilinear forms.* On a compact boundaryless
Riemannian manifold {lean}`M`, let {lean}`B` be a field of bilinear forms on a fixed
finite-dimensional normed space {lean}`V` such that $`(y, w) \mapsto B y w w` is continuous and each
$`z \mapsto B z w w` is $`C^2`. Suppose that for every point {lean}`y` and every unit vector
{lean}`v` minimizing $`B(y, w, w)` over the unit vectors $`w`, with {lean}`B y v v < -C`, the
function $`z \mapsto B z v v` has negative Laplace–Beltrami operator at {lean}`y`. Then
$`-C \|v\|^2 \le B(y, v, v)` for every {lean}`y` and {lean}`v`.

For symmetric bilinear forms on an inner product space this is the lower bound $`B \ge -C g` on the
least eigenvalue, from a hypothesis at its unit eigenvectors only
({name}`TauCeti.Manifold.le_of_isLeast_of_laplaceBeltrami_neg`). The regularity hypotheses
{lean}`hc` and {lean}`hB` hold for every $`C^2` field of continuous bilinear forms. -/
theorem forall_le_apply_self_of_laplaceBeltrami_neg [CompactSpace M] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : M → LinearMap.BilinForm ℝ V} (hc : Continuous fun p : M × V ↦ B p.1 p.2 p.2)
    (hB : ∀ w, ContMDiff I 𝓘(ℝ) 2 fun z ↦ B z w w) {C : ℝ}
    (hΔ : ∀ y, ∀ v : V, ‖v‖ = 1 → (∀ w : V, ‖w‖ = 1 → B y v v ≤ B y w w) → B y v v < -C →
      laplaceBeltrami I (fun z ↦ B z v v) y < 0)
    (y : M) : ∀ v : V, -C * ‖v‖ ^ 2 ≤ B y v v := by
  intro v
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [Subsingleton.elim v 0]
  set S := Metric.sphere (0 : V) 1
  set q : M → V → ℝ := fun y w ↦ B y w w with hq_def
  have hS : IsCompact S := isCompact_sphere 0 1
  -- The least value `μ y` of `q y` on the unit sphere.
  set μ : M → ℝ := fun y ↦ sInf (q y '' S)
  have hμ : ∀ y, IsLeast (q y '' S) (μ y) := fun y ↦
    (hS.image (hc.comp (Continuous.prodMk_right y))).isLeast_sInf
      ((NormedSpace.sphere_nonempty.2 zero_le_one).image _)
  -- A unit vector attaining `μ y` minimizes `q y` on the unit sphere.
  have hmin : ∀ y v, q y v = μ y → ∀ w : V, ‖w‖ = 1 → q y v ≤ q y w :=
    fun y v hv w hw ↦
      hv.le.trans ((hμ y).2 (Set.mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw)))
  have hlow : -C ≤ μ y :=
    le_of_isLeast_of_laplaceBeltrami_neg (I := I) hμ (hS.continuous_sInf hc).lowerSemicontinuous
      (fun _ w _ _ _ ↦ (hB w).contMDiffAt)
      (fun x w hw hwx hlt ↦ hΔ x w (mem_sphere_zero_iff_norm.1 hw) (hmin x w hwx)
        (hwx.trans_lt hlt)) y
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- Scale `v` to the unit vector `u = v / ‖v‖`, at which `q y u ≥ μ y ≥ -C`.
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ S := mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hv)
  have hvu : v = ‖v‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.2 hv) v).symm
  have hqu : μ y ≤ q y u := (hμ y).2 (Set.mem_image_of_mem _ hu)
  have hscale : B y v v = ‖v‖ ^ 2 * q y u := by
    conv_lhs => rw [hvu]
    simp only [hq_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hscale]
  nlinarith [sq_nonneg ‖v‖]

/-- *The comparison principle* for semilinear equations $`\Delta u = h(x, u)` on a compact
boundaryless Riemannian manifold, with $`h(x, \cdot)` strictly increasing for every $`x`: a $`C^2`
subsolution $`h(x, u) \le \Delta u` lies below a $`C^2` supersolution $`\Delta v \le h(x, v)`. -/
theorem le_of_le_laplaceBeltrami_of_laplaceBeltrami_le [CompactSpace M] {h : M → ℝ → ℝ}
    (hh : ∀ x, StrictMono (h x)) {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (hsub : ∀ x, h x (u x) ≤ laplaceBeltrami I u x)
    (hsuper : ∀ x, laplaceBeltrami I v x ≤ h x (v x)) : u ≤ v := by
  intro y
  have : Nonempty M := ⟨y⟩
  -- At a maximum `x₀` of `u - v`, the Laplacian of `u - v` is nonpositive.
  obtain ⟨x₀, hx₀, hmax⟩ := exists_forall_ge_and_laplaceBeltrami_nonpos (f := u - v) (hu.sub hv)
  rw [laplaceBeltrami_sub I hu hv] at hmax
  -- Hence `h x₀ (u x₀) ≤ h x₀ (v x₀)`, so `u x₀ ≤ v x₀` by strict monotonicity.
  have hle : u x₀ ≤ v x₀ :=
    (hh x₀).le_iff_le.1 (by linarith [hsub x₀, hsuper x₀])
  have hy : u y - v y ≤ u x₀ - v x₀ := hx₀ y
  linarith

/-- *The maximum principle bound for a quadratic subsolution.* On a compact boundaryless Riemannian
manifold, a $`C^2` function {lean}`u` with $`a u^2 - b u \le \Delta u` and $`a > 0` satisfies
$`u \le \max (b / a) 0`. For instance a subsolution of $`-\Delta u / 2 + (r / 4) (u - 1) u \le k u`
with $`r > 0` and $`k \ge 0` is at most $`1 + 4 k / r`. -/
theorem le_max_div_zero_of_mul_sq_sub_mul_le_laplaceBeltrami [CompactSpace M] {u : M → ℝ}
    {a b : ℝ} (ha : 0 < a) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (h : ∀ x, a * u x ^ 2 - b * u x ≤ laplaceBeltrami I u x) (x : M) :
    u x ≤ max (b / a) 0 := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨x₀, hx₀, hΔ⟩ := exists_forall_ge_and_laplaceBeltrami_nonpos hu
  refine (hx₀ x).trans ?_
  rcases le_or_gt (u x₀) 0 with hu₀ | hu₀
  · exact hu₀.trans (le_max_right _ _)
  -- At the maximum `Δu ≤ 0`, so `(a u) u ≤ b u`, and `u > 0` there.
  have hle : u x₀ * a * u x₀ ≤ b * u x₀ := by linarith [h x₀]
  exact le_max_of_le_left ((le_div_iff₀ ha).2 (le_of_mul_le_mul_right hle hu₀))

variable {K : Set M}

/-- *Strict weak maximum principle.* A function that is continuous on a nonempty compact set
{lean}`K`, and $`C^2` with positive Laplacian on the interior of {lean}`K`, attains its maximum over
{lean}`K` at a point of {lean}`K \ interior K`. -/
theorem exists_mem_sdiff_interior_isMaxOn_of_laplaceBeltrami_pos (hK : IsCompact K)
    (hne : K.Nonempty) {w : M → ℝ} (hcont : ContinuousOn w K)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hpos : ∀ x ∈ interior K, 0 < laplaceBeltrami I w x) :
    ∃ x ∈ K \ interior K, IsMaxOn w K x := by
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨x, ⟨hxK, fun hx ↦ ?_⟩, hmax⟩
  exact (hpos x hx).not_ge (laplaceBeltrami_nonpos_of_isLocalMax (hw x hx)
    BoundarylessManifold.isInteriorPoint (hmax.isLocalMax (mem_interior_iff_mem_nhds.1 hx)))

/-- *Strict weak minimum principle.* A function that is continuous on a nonempty compact set
{lean}`K`, and $`C^2` with negative Laplacian on the interior of {lean}`K`, attains its minimum over
{lean}`K` at a point of {lean}`K \ interior K`. -/
theorem exists_mem_sdiff_interior_isMinOn_of_laplaceBeltrami_neg (hK : IsCompact K)
    (hne : K.Nonempty) {w : M → ℝ} (hcont : ContinuousOn w K)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hneg : ∀ x ∈ interior K, laplaceBeltrami I w x < 0) :
    ∃ x ∈ K \ interior K, IsMinOn w K x := by
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨x, ⟨hxK, fun hx ↦ ?_⟩, hmin⟩
  exact (hneg x hx).not_ge (laplaceBeltrami_nonneg_of_isLocalMin (hw x hx)
    BoundarylessManifold.isInteriorPoint (hmin.isLocalMin (mem_interior_iff_mem_nhds.1 hx)))

/-- *Weak maximum principle with a strict interior condition.* Let {lean}`w` be continuous on a
compact set {lean}`K` and $`C^2` on its interior. If $`w \le 0` on {lean}`K \ interior K`, and
$`w < 0` at every interior point where $`\Delta w \le 0`, then $`w \le 0` on {lean}`K`. -/
theorem nonpos_of_forall_mem_sdiff_interior_nonpos_of_laplaceBeltrami_nonpos_imp_neg
    (hK : IsCompact K) {w : M → ℝ} (hcont : ContinuousOn w K)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hint : ∀ x ∈ interior K, laplaceBeltrami I w x ≤ 0 → w x < 0)
    (hbdry : ∀ x ∈ K \ interior K, w x ≤ 0) {z : M} (hz : z ∈ K) : w z ≤ 0 := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ hcont
  refine (hmax hz).trans ?_
  by_cases hx₀i : x₀ ∈ interior K
  · exact (hint x₀ hx₀i (laplaceBeltrami_nonpos_of_isLocalMax (hw x₀ hx₀i)
      BoundarylessManifold.isInteriorPoint
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hx₀i)))).le
  · exact hbdry x₀ ⟨hx₀, hx₀i⟩

/-- *Weak maximum principle.* Let {lean}`K` be compact and let {lean}`u` and {lean}`w` be continuous
on {lean}`K` and $`C^2` on its interior. If $`\Delta u \ge 0` and $`\Delta w > 0` on the interior of
{lean}`K`, then every upper bound of {lean}`u` on {lean}`K \ interior K` is an upper bound of
{lean}`u` on {lean}`K`. -/
theorem le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_interior_le (hK : IsCompact K)
    {u w : M → ℝ} (hcu : ContinuousOn u K) (hcw : ContinuousOn w K)
    (hu : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ interior K, 0 ≤ laplaceBeltrami I u x)
    (hΔw : ∀ x ∈ interior K, 0 < laplaceBeltrami I w x) {c : ℝ}
    (hc : ∀ x ∈ K \ interior K, u x ≤ c) {x : M} (hx : x ∈ K) : u x ≤ c := by
  refine (hK.bddAbove_image hcw).le_of_forall_pos_exists_add_mul_le fun ε hε ↦ ?_
  have hεw (y : M) (hy : y ∈ interior K) : ContMDiffAt I 𝓘(ℝ) 2 (ε • w) y :=
    (contMDiffAt_const (c := ε)).mul (hw y hy)
  have hv (y : M) (hy : y ∈ interior K) : ContMDiffAt I 𝓘(ℝ) 2 (u + ε • w) y :=
    (hu y hy).add (hεw y hy)
  obtain ⟨z, hz, hmax⟩ := exists_mem_sdiff_interior_isMaxOn_of_laplaceBeltrami_pos hK
    ⟨x, hx⟩ (hcu.add (hcw.const_smul ε)) hv fun y hy ↦ by
      rw [laplaceBeltrami_add_of_contMDiffAt I (hu y hy) (hεw y hy),
        laplaceBeltrami_smul_of_contMDiffAt I ε (hw y hy)]
      exact add_pos_of_nonneg_of_pos (hΔu y hy) (mul_pos hε (hΔw y hy))
  exact ⟨z, hz.1, isMaxOn_iff.1 hmax x hx, hc z hz⟩

/-- *Weak minimum principle.* Let {lean}`K` be compact and let {lean}`u` and {lean}`w` be continuous
on {lean}`K` and $`C^2` on its interior. If $`\Delta u \le 0` and $`\Delta w > 0` on the interior of
{lean}`K`, then every lower bound of {lean}`u` on {lean}`K \ interior K` is a lower bound of
{lean}`u` on {lean}`K`. -/
theorem ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_interior_ge (hK : IsCompact K)
    {u w : M → ℝ} (hcu : ContinuousOn u K) (hcw : ContinuousOn w K)
    (hu : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ interior K, laplaceBeltrami I u x ≤ 0)
    (hΔw : ∀ x ∈ interior K, 0 < laplaceBeltrami I w x) {c : ℝ}
    (hc : ∀ x ∈ K \ interior K, c ≤ u x) {x : M} (hx : x ∈ K) : c ≤ u x := by
  apply neg_le_neg_iff.mp
  refine le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_interior_le hK hcu.neg hcw
    (fun y hy ↦ (hu y hy).neg) hw ?_ hΔw (fun y hy ↦ neg_le_neg (hc y hy)) hx
  intro y hy
  rw [← neg_one_smul ℝ u, laplaceBeltrami_smul_of_contMDiffAt I (-1) (hu y hy)]
  simpa only [neg_one_mul, neg_nonneg] using hΔu y hy

end TauCeti.Manifold
