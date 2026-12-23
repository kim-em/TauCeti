/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.Analysis.Normed.Lp.GraphDomain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.FDeriv.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives along coordinate slices of an $`L^p` product

For a function $`g` on the $`L^p` product {forward_lean}`WithLp p (F × E)`, freezing one coordinate
gives a function of the other coordinate alone. Its derivative is the derivative of $`g` in the
corresponding coordinate direction: along the line $`s \mapsto (s, y)` in the first factor
$`\mathbb{k}` it is $`\operatorname{fderiv}(\mathbb{k}, g, (t, y), (1, 0))`, and on the slice
$`z \mapsto (t, z)` it is $`w \mapsto \operatorname{fderiv}(\mathbb{k}, g, (t, y), (0, w))`. These
are the chain rules used to compute integrals over a half-space $`\{x \mid a < x_1\}` one normal
line or one tangential slice at a time, as in Fubini-type proofs of the divergence theorem. A map
$`w \mapsto (f w, g w)` into the product is differentiated componentwise, and a separated product
$`x \mapsto A(x_1) \cdot B(x_2)` on {forward_lean}`WithLp p (𝕜 × 𝕜)` coordinatewise. The file also
computes the derivative of the normal graph parametrization $`y \mapsto (\varphi y, y)`: it is the
graph $`x \mapsto (A x, x)` of the derivative $`A` of $`\varphi`, so its geometric Jacobian is the
classical surface factor $`\sqrt{1 + \|A\|^2}`. In every codimension, the derivative of the graph
parametrization $`x \mapsto (x, \varphi x)` of $`\varphi : V \to W` is the linear graph
$`v \mapsto (v, A v)` of its derivative $`A`.

## Main declarations

* {forward}`TauCeti.hasDerivAt_comp_toLp_fst`: the derivative of $`g` along a line in the first
  factor is its derivative in the direction $`(1, 0)`.
* {forward}`TauCeti.fderiv_comp_toLp_snd`: the derivative of $`g` on a slice of the second factor is
  its derivative in the direction $`(0, w)`.
* {forward}`TauCeti.fderiv_toLp_prodMk_apply`: the derivative of $`w \mapsto (f w, g w)` is
  $`v \mapsto (df v, dg v)`.
* {forward}`TauCeti.norm_fderiv_le_norm_fderiv_toLp_prodMk_left`,
  {forward}`TauCeti.norm_fderiv_le_norm_fderiv_toLp_prodMk_right`,
  {forward}`TauCeti.norm_fderiv_toLp_prodMk_apply_sq`: the derivative of $`w \mapsto (f w, g w)`
  dominates those of $`f` and $`g`, and in the Euclidean product its value on $`v` has squared
  length $`\|df(v)\|^2 + \|dg(v)\|^2`.
* {forward}`TauCeti.fderiv_toLp_const_prodMk_apply`: with a constant first coordinate the derivative
  is $`v \mapsto (0, dg v)` at every point.
* {forward}`TauCeti.hasFDerivAt_mul_fst_snd`, {forward}`TauCeti.contDiff_mul_fst_snd`: a product
  $`x \mapsto A(x_1) \cdot B(x_2)` of functions of the two coordinates of
  {forward_lean}`WithLp p (𝕜 × 𝕜)` is differentiable, with partial derivatives $`A' B` and $`A B'`,
  and a product of $`C^n` scalar functions of the two coordinates of
  {forward_lean}`WithLp p (E × F)` is $`C^n`.
* {forward}`TauCeti.gradient_eq_toLp`: on the Euclidean plane, a function differentiable at $`x`
  with derivative $`a \cdot \operatorname{fst} + b \cdot \operatorname{snd}` (partial derivatives
  $`a` and $`b`) has gradient $`(a, b)`.
* {forward}`DifferentiableAt.fderiv_withLp_snd`: the derivative of the second component of a map
  into the product is the second component of its derivative.
* {forward}`WithLp.hasFDerivAt_inv_snd`: the derivative of the reciprocal $`q \mapsto q_2^{-1}` of
  the last coordinate of {forward_lean}`WithLp p (F × 𝕜)`, away from $`q_2 = 0`.
* {forward}`HasFDerivWithinAt.normalGraphEmbedding`, {forward}`HasFDerivAt.normalGraphEmbedding`:
  the derivative of a graph parametrization is the graph of the derivative.
* {forward}`DifferentiableAt.fderiv_normalGraphEmbedding`: the Fréchet derivative of a graph
  parametrization at a differentiability point.
* {forward}`DifferentiableAt.injective_fderiv_normalGraphEmbedding`: that derivative is injective.
* {forward}`DifferentiableAt.range_fderiv_normalGraphEmbedding`: the range of that derivative is the
  linear tangent graph.
* {forward}`DifferentiableAt.normDet_fderiv_normalGraphEmbedding`: the geometric Jacobian of a graph
  parametrization is $`\sqrt{1 + \|D\varphi\|^2}`.
* {forward}`HasFDerivWithinAt.graph`, {forward}`HasFDerivAt.graph`,
  {forward}`DifferentiableAt.fderiv_graph`: the derivative of the graph parametrization
  $`x \mapsto (x, \varphi x)` is the linear graph {name}`ContinuousLinearMap.graphL` of the
  derivative.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {p : ENNReal} [Fact (1 ≤ p)]

/-- Along the line $`s \mapsto (s, y)` in the first factor of {lean}`WithLp p (𝕜 × E)`, the
derivative of a function differentiable at $`(t, y)` is its derivative in the direction $`(1, 0)`.
-/
theorem hasDerivAt_comp_toLp_fst {g : WithLp p (𝕜 × E) → G} {t : 𝕜} {y : E}
    (hg : DifferentiableAt 𝕜 g (WithLp.toLp p (t, y))) :
    HasDerivAt (fun s : 𝕜 ↦ g (WithLp.toLp p (s, y)))
      (fderiv 𝕜 g (WithLp.toLp p (t, y)) (WithLp.toLp p (1, (0 : E)))) t := by
  have hl : HasDerivAt (fun s : 𝕜 ↦ WithLp.toLp p (s, y)) (WithLp.toLp p (1, (0 : E))) t :=
    ((WithLp.prodContinuousLinearEquiv p 𝕜 𝕜 E).symm.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  exact hg.hasFDerivAt.comp_hasDerivAt t hl

/-- On the slice $`z \mapsto (t, z)` of the second factor of {lean}`WithLp p (F × E)`, the
derivative of a function differentiable at $`(t, y)`, applied to a direction {lean}`w` of {lean}`E`,
is its derivative in the direction $`(0, w)`. -/
theorem fderiv_comp_toLp_snd {g : WithLp p (F × E) → G} {t : F} {y : E}
    (hg : DifferentiableAt 𝕜 g (WithLp.toLp p (t, y))) (w : E) :
    fderiv 𝕜 (fun z : E ↦ g (WithLp.toLp p (t, z))) y w =
      fderiv 𝕜 g (WithLp.toLp p (t, y)) (WithLp.toLp p (0, w)) := by
  have hl : HasFDerivAt (fun z : E ↦ WithLp.toLp p (t, z))
      ((WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.toContinuousLinearMap.comp
        ((0 : E →L[𝕜] F).prod (ContinuousLinearMap.id 𝕜 E))) y :=
    ((WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.hasFDerivAt).comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  have h : HasFDerivAt (fun z : E ↦ g (WithLp.toLp p (t, z))) _ y := hg.hasFDerivAt.comp y hl
  rw [h.fderiv]
  simp

/-- The derivative of a map $`w \mapsto (f w, g w)` into {lean}`WithLp p (F × E)`, applied to a
direction {lean}`v`, is $`(\operatorname{df}(v), \operatorname{dg}(v))`. -/
theorem fderiv_toLp_prodMk_apply {f : G → F} {g : G → E} {y : G}
    (hf : DifferentiableAt 𝕜 f y) (hg : DifferentiableAt 𝕜 g y) (v : G) :
    fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y v =
      WithLp.toLp p (fderiv 𝕜 f y v, fderiv 𝕜 g y v) := by
  have h : HasFDerivAt (fun w ↦ WithLp.toLp p (f w, g w))
      ((WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.toContinuousLinearMap.comp
        ((fderiv 𝕜 f y).prod (fderiv 𝕜 g y))) y :=
    (WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.hasFDerivAt.comp y
      (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  rw [h.fderiv]
  simp

/-- The derivative of a map $`w \mapsto (f w, g w)` into the $`L^p` product dominates the derivative
of {lean}`f`. -/
theorem norm_fderiv_le_norm_fderiv_toLp_prodMk_left {f : G → F} {g : G → E} {y : G}
    (hg : DifferentiableAt 𝕜 g y) :
    ‖fderiv 𝕜 f y‖ ≤ ‖fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y‖ := by
  by_cases hf : DifferentiableAt 𝕜 f y
  swap
  · rw [fderiv_zero_of_not_differentiableAt hf, norm_zero]
    exact norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h := (WithLp.norm_fst_le (x := fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y v)).trans
    (ContinuousLinearMap.le_opNorm _ v)
  rwa [fderiv_toLp_prodMk_apply hf hg, WithLp.toLp_fst] at h

/-- The derivative of a map $`w \mapsto (f w, g w)` into the $`L^p` product dominates the derivative
of {lean}`g`. -/
theorem norm_fderiv_le_norm_fderiv_toLp_prodMk_right {f : G → F} {g : G → E} {y : G}
    (hf : DifferentiableAt 𝕜 f y) :
    ‖fderiv 𝕜 g y‖ ≤ ‖fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y‖ := by
  by_cases hg : DifferentiableAt 𝕜 g y
  swap
  · rw [fderiv_zero_of_not_differentiableAt hg, norm_zero]
    exact norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h := (WithLp.norm_snd_le (x := fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y v)).trans
    (ContinuousLinearMap.le_opNorm _ v)
  rwa [fderiv_toLp_prodMk_apply hf hg, WithLp.toLp_snd] at h

/-- In the Euclidean product, the derivative of a map $`w \mapsto (f w, g w)` in the direction
{lean}`v` has squared length $`\|df(v)\|^2 + \|dg(v)\|^2`. -/
theorem norm_fderiv_toLp_prodMk_apply_sq {f : G → F} {g : G → E} {y : G}
    (hf : DifferentiableAt 𝕜 f y) (hg : DifferentiableAt 𝕜 g y) (v : G) :
    ‖fderiv 𝕜 (fun w ↦ WithLp.toLp 2 (f w, g w)) y v‖ ^ 2 =
      ‖fderiv 𝕜 f y v‖ ^ 2 + ‖fderiv 𝕜 g y v‖ ^ 2 := by
  rw [fderiv_toLp_prodMk_apply hf hg, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- The derivative of a map $`w \mapsto (c, g w)` into {lean}`WithLp p (F × E)` with constant first
coordinate, applied to a direction {lean}`v`, is $`(0, \operatorname{dg}(v))`. This holds at every
point: where {lean}`g` is not differentiable, neither is the map, and both derivatives vanish. -/
@[simp]
theorem fderiv_toLp_const_prodMk_apply (c : F) (g : G → E) (y v : G) :
    fderiv 𝕜 (fun w ↦ WithLp.toLp p (c, g w)) y v = WithLp.toLp p (0, fderiv 𝕜 g y v) := by
  by_cases hg : DifferentiableAt 𝕜 g y
  · rw [fderiv_toLp_prodMk_apply (differentiableAt_const c) hg]
    simp
  · have h : ¬DifferentiableAt 𝕜 (fun w ↦ WithLp.toLp p (c, g w)) y := fun h ↦
      hg (by simpa [Function.comp_def] using (WithLp.sndL p 𝕜 F E).differentiableAt.comp y h)
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hg,
      zero_apply, zero_apply]
    exact (WithLp.toLp_zero (V := F × E) p).symm

/-- The derivative of the second component {lean}`fun w => (g w).snd` of a map into
{lean}`WithLp p (F × E)`, differentiable at {lean}`y`, is the second component of the derivative of
{lean}`g`. -/
theorem _root_.DifferentiableAt.fderiv_withLp_snd {g : G → WithLp p (F × E)} {y : G}
    (hg : DifferentiableAt 𝕜 g y) :
    fderiv 𝕜 (fun w ↦ (g w).snd) y = (WithLp.sndL p 𝕜 F E).comp (fderiv 𝕜 g y) :=
  ((WithLp.sndL p 𝕜 F E).hasFDerivAt.comp y hg.hasFDerivAt).fderiv

/-- The derivative of the reciprocal $`q \mapsto q_2^{-1}` of the last coordinate of
{lean}`WithLp p (F × 𝕜)`, away from $`q_2 = 0`. -/
theorem _root_.WithLp.hasFDerivAt_inv_snd {x : WithLp p (F × 𝕜)} (hx : x.snd ≠ 0) :
    HasFDerivAt (fun q : WithLp p (F × 𝕜) ↦ q.snd⁻¹) (-(x.snd ^ 2)⁻¹ • WithLp.sndL p 𝕜 F 𝕜) x := by
  simpa only [Function.comp_def, WithLp.sndL_apply] using
    (hasDerivAt_inv hx).comp_hasFDerivAt x (WithLp.sndL p 𝕜 F 𝕜).hasFDerivAt

section Separated

open scoped Gradient

/-- A product $`x \mapsto A(x_1) \cdot B(x_2)` of differentiable functions of the two coordinates of
{lean}`WithLp p (𝕜 × 𝕜)` is differentiable, with partial derivatives $`A' B` and {lean}`A B'`. -/
theorem hasFDerivAt_mul_fst_snd {A B : 𝕜 → 𝕜} {A' B' : 𝕜} {x : WithLp p (𝕜 × 𝕜)}
    (hA : HasDerivAt A A' x.fst) (hB : HasDerivAt B B' x.snd) :
    HasFDerivAt (fun y : WithLp p (𝕜 × 𝕜) ↦ A y.fst * B y.snd)
      ((A' * B x.snd) • WithLp.fstL p 𝕜 𝕜 𝕜 + (A x.fst * B') • WithLp.sndL p 𝕜 𝕜 𝕜) x := by
  have h1 := hA.comp_hasFDerivAt x (WithLp.fstL p 𝕜 𝕜 𝕜).hasFDerivAt
  have h2 := hB.comp_hasFDerivAt x (WithLp.sndL p 𝕜 𝕜 𝕜).hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_
  ext w
  simp only [Function.comp_apply, add_apply, smul_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    smul_eq_mul]
  ring

/-- A product $`x \mapsto A(x_1) \cdot B(x_2)` of $`C^n` scalar functions of the two coordinates of
{lean}`WithLp p (E × F)` is $`C^n`. -/
theorem contDiff_mul_fst_snd {n : WithTop ℕ∞} {A : E → 𝕜} {B : F → 𝕜} (hA : ContDiff 𝕜 n A)
    (hB : ContDiff 𝕜 n B) : ContDiff 𝕜 n (fun y : WithLp p (E × F) ↦ A y.fst * B y.snd) :=
  (hA.comp (WithLp.fstL p 𝕜 E F).contDiff).mul (hB.comp (WithLp.sndL p 𝕜 E F).contDiff)

/-- On the Euclidean plane {lean}`WithLp 2 (ℝ × ℝ)`, a function differentiable at {lean}`x` with
derivative $`a \cdot \operatorname{fst} + b \cdot \operatorname{snd}` (partial derivatives {lean}`a`
and {lean}`b`) has gradient $`(a, b)` there. Partial derivatives alone do not suffice: the
hypothesis is full differentiability at {lean}`x`. -/
theorem gradient_eq_toLp {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b : ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (h : HasFDerivAt f (a • WithLp.fstL 2 ℝ ℝ ℝ + b • WithLp.sndL 2 ℝ ℝ ℝ) x) :
    ∇ f x = WithLp.toLp 2 (a, b) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, h.fderiv, WithLp.prod_inner_apply]
  simp [mul_comm]

end Separated

section Graph

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Within a parameter set, the derivative of the graph parametrization $`x \mapsto (x, \varphi x)`
into {lean}`WithLp 2 (V × W)` is the linear graph of the within-derivative of {lean}`φ`. -/
theorem _root_.HasFDerivWithinAt.graph {φ : V → W} {φ' : V →L[ℝ] W} {s : Set V} {x : V}
    (hφ : HasFDerivWithinAt φ φ' s x) :
    HasFDerivWithinAt (fun y ↦ WithLp.toLp 2 (y, φ y)) φ'.graphL s x :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.hasFDerivAt.comp_hasFDerivWithinAt x
    ((hasFDerivWithinAt_id x s).prodMk hφ)).congr_fderiv (by ext v; simp)

/-- The derivative of the graph parametrization $`x \mapsto (x, \varphi x)` into
{lean}`WithLp 2 (V × W)` is the linear graph of the derivative of {lean}`φ`. -/
theorem _root_.HasFDerivAt.graph {φ : V → W} {φ' : V →L[ℝ] W} {x : V}
    (hφ : HasFDerivAt φ φ' x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (y, φ y)) φ'.graphL x :=
  hasFDerivWithinAt_univ.mp (hφ.hasFDerivWithinAt.graph (s := Set.univ))

/-- At a differentiability point, the Fréchet derivative of the graph parametrization
$`x \mapsto (x, \varphi x)` is the continuous linear graph of the derivative. -/
theorem _root_.DifferentiableAt.fderiv_graph {φ : V → W} {x : V} (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (fun y ↦ WithLp.toLp 2 (y, φ y)) x = (fderiv ℝ φ x).graphL :=
  hφ.hasFDerivAt.graph.fderiv

end Graph

section NormalGraph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Within a parameter set, the derivative of a graph parametrization is the graph of the
within-derivative. -/
theorem _root_.HasFDerivWithinAt.normalGraphEmbedding {φ : V → ℝ} {φ' : V →L[ℝ] ℝ}
    {s : Set V} {x : V} (hφ : HasFDerivWithinAt φ φ' s x) :
    HasFDerivWithinAt (TauCeti.normalGraphEmbedding φ) φ'.normalGraphL s x := by
  -- Swapping the coordinates of the `L²` product turns `y ↦ (y, φ y)` into `y ↦ (φ y, y)`.
  have h := (LinearIsometryEquiv.withLpProdComm 2 ℝ V ℝ).toContinuousLinearEquiv.hasFDerivAt
    |>.comp_hasFDerivWithinAt x hφ.graph
  simp only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.withLpProdComm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    ← normalGraphEmbedding_apply] at h
  refine h.congr_fderiv ?_
  ext v
  simp [normalGraphEmbedding_apply]

/-- The derivative of a graph parametrization is the graph of the derivative. -/
theorem _root_.HasFDerivAt.normalGraphEmbedding {φ : V → ℝ} {φ' : V →L[ℝ] ℝ} {x : V}
    (hφ : HasFDerivAt φ φ' x) :
    HasFDerivAt (TauCeti.normalGraphEmbedding φ) φ'.normalGraphL x :=
  hasFDerivWithinAt_univ.mp (hφ.hasFDerivWithinAt.normalGraphEmbedding (s := Set.univ))

/-- At a differentiability point, the Fréchet derivative of a graph parametrization is the
continuous linear graph of the derivative. -/
theorem _root_.DifferentiableAt.fderiv_normalGraphEmbedding {φ : V → ℝ} {x : V}
    (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (TauCeti.normalGraphEmbedding φ) x = (fderiv ℝ φ x).normalGraphL :=
  hφ.hasFDerivAt.normalGraphEmbedding.fderiv

/-- At a differentiability point, the Fréchet derivative of a graph parametrization is
injective. -/
theorem _root_.DifferentiableAt.injective_fderiv_normalGraphEmbedding {φ : V → ℝ} {x : V}
    (hφ : DifferentiableAt ℝ φ x) :
    Function.Injective (fderiv ℝ (TauCeti.normalGraphEmbedding φ) x) := by
  rw [hφ.fderiv_normalGraphEmbedding]
  exact (fderiv ℝ φ x).injective_normalGraphL

/-- At a differentiability point of {lean}`φ`, the range of the derivative of the normal graph
parametrization is the linear graph of {lean}`fderiv ℝ φ x`. This is the tangent plane to a $`C^1`
normal graph at the corresponding point. -/
theorem _root_.DifferentiableAt.range_fderiv_normalGraphEmbedding {φ : V → ℝ} {x : V}
    (hφ : DifferentiableAt ℝ φ x) :
    (LinearMap.range (fderiv ℝ (TauCeti.normalGraphEmbedding φ) x).toLinearMap :
      Set (WithLp 2 (ℝ × V))) =
      {z | z.fst = fderiv ℝ φ x z.snd} := by
  rw [hφ.fderiv_normalGraphEmbedding]
  exact (fderiv ℝ φ x).range_normalGraphL

/-- At a differentiability point, the geometric Jacobian of a normal graph parametrization is
the classical surface factor $`\sqrt{1 + \|D\varphi\|^2}`. -/
theorem _root_.DifferentiableAt.normDet_fderiv_normalGraphEmbedding {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] {φ : U → ℝ} {x : U}
    (hφ : DifferentiableAt ℝ φ x) :
    (fderiv ℝ (TauCeti.normalGraphEmbedding φ) x).normDet =
      Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2) := by
  rw [hφ.fderiv_normalGraphEmbedding, ContinuousLinearMap.normDet_normalGraphL]

end NormalGraph

end TauCeti

end
