/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.Mixed
public import TauCeti.Analysis.Sobolev.Semiclassical.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed semiclassical Sobolev norms in a tube

Let $`E` be a finite-dimensional real inner product space and $`V` a subspace of $`E`. Near a
submanifold of a manifold, after choosing a tube, $`V` plays the role of the normal directions and
its orthogonal complement $`V^\perp` that of the tangent, or horizontal, directions. Fields that
concentrate at the scale $`h` around the submanifold vary on the scale $`h` in the normal directions
but only on a scale of order one along it, as the rescaled Seiberg–Witten fields near a
pseudoholomorphic curve in Taubes's large-parameter analysis do, at the scale $`h = (2r)^{-1/2}`.
The natural norms for them weight the normal derivatives by powers of $`h`, leave the horizontal
derivatives unscaled, and normalize the volume by the normal volume $`h^{\dim V}` of the tube.

*Mixed derivatives.* The mixed derivative $`\partial^{a, n - a} f(x)` of order $`(a, n - a)`
({name}`Submodule.mixedIteratedFDeriv`) is the $`n`-th derivative $`D^n f x` with its first $`a`
arguments projected to the horizontal subspace $`V^\perp` and the other $`n - a` to the normal
subspace $`V`. It is defined in {module}`TauCeti.Analysis.Calculus.IteratedFDeriv.Mixed`, together
with its pointwise calculus, and the *normal dilation* {name}`Submodule.normalDilation` applied to
$`V` and $`t`, which fixes $`V^\perp` and multiplies $`V` by $`t`, in
{module}`TauCeti.Analysis.InnerProductSpace.Projection.NormalDilation`. This file turns the
pointwise bounds into $`L^p` bounds ({forward}`Submodule.memLp_iteratedFDeriv_and_lpNorm_le`,
{forward}`Submodule.lpNorm_mixedIteratedFDeriv_fderiv_apply_le_of_mem`,
{forward}`Submodule.lpNorm_mixedIteratedFDeriv_fderiv_apply_le_of_mem_orthogonal`) and builds the
$`L^2` norms from them.

*The mixed norm.* The mixed semiclassical Sobolev norm of order $`j` at scale $`h` is

$`\|f\|_{j,h,V} = h^{-\dim V / 2} \sum_{n \le j} \sum_{a \le n} h^{n - a} \|\partial^{a, n - a} f\|_2`

({forward}`Submodule.mixedSemiclassicalSobolevNorm`): each normal derivative costs a factor $`h`,
each horizontal one none. At scales $`h \ge 0` it is a seminorm on fields of class $`C^j` with
square-integrable mixed derivatives ({forward}`Submodule.mixedSemiclassicalSobolevNorm_neg`,
{forward}`Submodule.mixedSemiclassicalSobolevNorm_const_smul`,
{forward}`Submodule.mixedSemiclassicalSobolevNorm_add_le`,
{forward}`Submodule.mixedSemiclassicalSobolevNorm_sum_le`). The normal dilation by $`h` reads a
field in the rescaled normal coordinate $`w = y / h`, $`y \in V`: for $`h > 0`, the mixed norm at
scale $`h` is the mixed norm at scale one of the dilated field
$`f \circ \operatorname{normalDilation}(V, h)`, that is, the unweighted mixed norm
$`\sum_{a + b \le j} \|\nabla^a \partial_w^b v\|_2` of the rescaled field $`v` against
$`d\mathrm{vol}\, dw` ({forward}`Submodule.mixedSemiclassicalSobolevNorm_eq_comp_normalDilation`).

At scale one the mixed norm is equivalent to the ordinary Sobolev norm
$`\sum_{n \le j} \|D^n f\|_2`, with constants depending only on $`j`
({forward}`Submodule.memLp_iteratedFDeriv_and_semiclassicalSobolevNorm_one_le`,
{forward}`Submodule.mixedSemiclassicalSobolevNorm_one_le_mul_semiclassicalSobolevNorm_one`).
Together with the dilation identity, the mixed norm at scale $`h` is equivalent to the Sobolev norm
of the dilated field, with the same constants
({forward}`Submodule.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le`,
{forward}`Submodule.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation`).
This gives the *Sobolev embedding uniformly in the scale*: if $`2j > \dim E`, then
$`|f(x)| \le C \|f\|_{j,h,V}` for every real-valued $`f` of class $`C^j` whose mixed derivatives
through total order $`j` are square integrable, and every $`h > 0`, with $`C` independent of $`h`
({forward}`Submodule.exists_norm_le_mul_mixedSemiclassicalSobolevNorm`). This is the pointwise
control of real-valued functions in the tube norms; the volume normalization $`h^{-\dim V / 2}` is
the one that makes it uniform.

*Derivatives.* A horizontal derivative is bounded from order $`j + 1` to order $`j` with no loss in
$`h`, $`\|\partial_e f\|_{j,h,V} \le \|e\| \|f\|_{j+1,h,V}` for $`e \in V^\perp`
({forward}`Submodule.mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem_orthogonal`), while a
normal derivative costs one factor of the scale,
$`h \|\partial_v f\|_{j,h,V} \le \|v\| \|f\|_{j+1,h,V}` for $`v \in V`
({forward}`Submodule.mul_mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem`). These are the graph
derivatives $`(h \partial_\nu, \nabla)` of the tube spaces; on the isotropic semiclassical norms of
{name}`TauCeti.semiclassicalSobolevNorm` every derivative costs a factor $`h`. Conversely they
control the next order: for orthonormal bases $`(b_i)` of $`V` and $`(c_l)` of $`V^\perp`,
$`\|f\|_{j+1,h,V} \le \|f\|_{0,h,V} + \sum_i \|h \partial_{b_i} f\|_{j,h,V} + \sum_l \|\partial_{c_l} f\|_{j,h,V}`
({forward}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_add_sum`), from the expansion of the last
slot of each mixed derivative in the basis
({forward}`Submodule.lpNorm_mixedIteratedFDeriv_succ_le_sum_of_le`,
{forward}`Submodule.lpNorm_mixedIteratedFDeriv_succ_succ_le_sum`). With the monotonicity of the
mixed norms in the order
({forward}`Submodule.mixedSemiclassicalSobolevNorm_le_mixedSemiclassicalSobolevNorm_of_le`), this is
what the commutator induction of
{module -checked}`TauCeti.Analysis.Sobolev.Semiclassical.CommutatorInduction` needs to raise an
estimate at level zero to every mixed norm.

*Multiplication.* The mixed derivatives of $`f \circ \operatorname{normalDilation}(V, h)` are square
integrable exactly when those of $`f` are
({forward}`Submodule.memLp_mixedIteratedFDeriv_comp_normalDilation_iff`), and the dilation commutes
with products, so estimates for the Sobolev norm at scale one transfer to the mixed norms with
constants independent of $`h`:

* the *algebra estimate*: if $`2j > \dim E`, then
  $`\|f g\|_{j,h,V} \le C \|f\|_{j,h,V} \|g\|_{j,h,V}` for real-valued $`f`, $`g`
  ({forward}`Submodule.exists_mixedSemiclassicalSobolevNorm_mul_le`);
* *multipliers*: multiplication by a scalar function $`g` with the mixed bounds
  $`h^{n - a} \|\partial^{a, n - a} g\| \le B` for $`a \le n \le j`, such as a cutoff varying on the
  scale $`h` in the normal directions and on the scale one in the horizontal directions (along the
  tube), is bounded, $`\|g \cdot f\|_{j,h,V} \le (j + 1)^2 8^j B \|f\|_{j,h,V}`, in every dimension
  and for every $`j` ({forward}`Submodule.mixedSemiclassicalSobolevNorm_smul_le_of_le_left`; with
  the roles of the two factors exchanged,
  {forward}`Submodule.mixedSemiclassicalSobolevNorm_smul_le_of_le_right`), and so is an
  operator-valued multiplier with such bounds, such as a change of frame
  ({forward}`Submodule.mixedSemiclassicalSobolevNorm_clm_apply_le_of_le_left`);
* *gauge equivalence*: for a gauge transformation $`u`, $`\|u\| = 1`, with these bounds, the inverse
  {forward_lean}`ū` has the same bounds, so
  $`\|f\|_{j,h,V} \le (j + 1)^2 8^j B \|u \cdot f\|_{j,h,V}`
  ({forward}`Submodule.mixedSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one`).

The algebra estimate is the uniform one of the isotropic semiclassical norms,
{name}`TauCeti.exists_semiclassicalSobolevNorm_mul_le`, at scale one, and the multiplier bounds are
{name}`TauCeti.semiclassicalSobolevNorm_smul_le_of_le_left`,
{name}`TauCeti.semiclassicalSobolevNorm_smul_le_of_le_right` and
{name}`TauCeti.semiclassicalSobolevNorm_clm_apply_le_of_le_left` at scale one, applied to the
normally dilated fields.

*Isometries.* A linear isometry carrying the normal subspace $`V` onto $`W` carries the mixed norm
along $`V` to that along $`W`
({forward}`Submodule.mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv`), so a tube may be read
in any orthonormal coordinates adapted to it. When every direction is normal, $`V = \top`, the mixed
norm is the isotropic semiclassical norm ({forward}`Submodule.mixedSemiclassicalSobolevNorm_top`).

The norms assume that $`E` is finite-dimensional and $`V` has an orthogonal projection. A product
tube model $`\operatorname{base} \times \operatorname{fibre}` is the case
$`E = \operatorname{WithLp}(2, \operatorname{base} \times \operatorname{fibre})` with $`V` the
fibre; the inner product space is needed for the Sobolev embedding, which the sup norm of a plain
product does not carry.

## Main definitions

* {forward}`Submodule.mixedSemiclassicalSobolevNorm` applied to $`V`, $`j`, $`h`, $`f`: the mixed
  norm $`\|f\|_{j,h,V}`.

## Main results

* {forward}`Submodule.mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv`: invariance under
  linear isometries carrying one normal subspace onto another.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_top`: along the whole space the mixed norm is
  the isotropic semiclassical norm.
* {forward}`Submodule.lpNorm_comp_normalDilation`: the change of variables under the normal
  dilation.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_add_le`: the triangle inequality for the mixed
  norm.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_eq_comp_normalDilation`: the mixed norm at scale
  $`h` is the unscaled mixed norm of the normally dilated field.
* {forward}`Submodule.exists_norm_le_mul_mixedSemiclassicalSobolevNorm`: the Sobolev embedding,
  uniformly in $`h`.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem_orthogonal`,
  {forward}`Submodule.mul_mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem`: horizontal
  derivatives are unscaled, normal derivatives cost a factor $`h`.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_add_sum`: the order $`j + 1` from the
  order $`0` and the order $`j` of the graph derivatives.
* {forward}`Submodule.exists_mixedSemiclassicalSobolevNorm_mul_le`: the algebra estimate, uniformly
  in $`h`.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_smul_le_of_le_left`,
  {forward}`Submodule.mixedSemiclassicalSobolevNorm_smul_le_of_le_right`,
  {forward}`Submodule.mixedSemiclassicalSobolevNorm_clm_apply_le_of_le_left`: multipliers with mixed
  semiclassical bounds.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one`: gauge equivalence.

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, _Seiberg–Witten and Gromov invariants for symplectic 4-manifolds_, First
  International Press Lecture Series 2 (2000).
-/

public section

noncomputable section

namespace Submodule

open MeasureTheory Module Finset
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Submodule ℝ E)
  [V.HasOrthogonalProjection]

/-! ### $`L^p` bounds on mixed derivatives -/

variable [MeasurableSpace E] {p : ℝ≥0∞} {μ : Measure E}

/-- If the {lean}`n`-th derivative of {lean}`f` is in $`L^p`, so is every mixed derivative of total
order {lean}`n`. -/
theorem memLp_mixedIteratedFDeriv {n : ℕ} {f : E → F} (hD : MemLp (iteratedFDeriv ℝ n f) p μ)
    (a : ℕ) : MemLp (V.mixedIteratedFDeriv n a f) p μ :=
  hD.of_le (((ContinuousMultilinearMap.compContinuousLinearMapL fun i : Fin n ↦
      if (i : ℕ) < a then Vᗮ.starProjection else V.starProjection).continuous
        |>.comp_aestronglyMeasurable hD.aestronglyMeasurable).congr <| .of_forall fun x ↦ by
      simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply, mixedIteratedFDeriv_def])
    (.of_forall fun x ↦ V.norm_mixedIteratedFDeriv_le n a f x)

/-- The mixed derivatives of total order $`n \le j` of a compactly supported function of class
$`C^j` are in every $`L^p`. -/
theorem memLp_mixedIteratedFDeriv_of_hasCompactSupport [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts μ] {j n : ℕ} (hn : n ≤ j) {f : E → F} (hf : ContDiff ℝ j f)
    (hc : HasCompactSupport f) (a : ℕ) : MemLp (V.mixedIteratedFDeriv n a f) p μ :=
  V.memLp_mixedIteratedFDeriv (hf.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hn)
    hc) a

/-- The $`L^p` norms of the mixed derivatives of a normal derivative:
$`\|\partial^{a, n - a} (\partial_v f)\|_p \le \|v\| \|\partial^{a, n + 1 - a} f\|_p` for
$`a \le n`, {lean}`f` of class $`C^{n+1}` and $`v \in V`. -/
theorem lpNorm_mixedIteratedFDeriv_fderiv_apply_le_of_mem {n a : ℕ} (ha : a ≤ n) {f : E → F}
    (hf : ContDiff ℝ (n + 1) f) (hm : MemLp (V.mixedIteratedFDeriv (n + 1) a f) p μ) {v : E}
    (hv : v ∈ V) :
    lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y v)) p μ ≤
      ‖v‖ * lpNorm (V.mixedIteratedFDeriv (n + 1) a f) p μ := by
  refine (lpNorm_mono_real (hm.norm.const_smul ‖v‖) fun x ↦
    V.norm_mixedIteratedFDeriv_fderiv_apply_le_of_mem ha hf.contDiffAt hv).trans_eq ?_
  rw [lpNorm_const_smul_of_nonneg (norm_nonneg v), lpNorm_norm hm.aestronglyMeasurable]

/-- The $`L^p` norms of the mixed derivatives of a horizontal derivative:
$`\|\partial^{a, n - a} (\partial_e f)\|_p \le \|e\| \|\partial^{a + 1, n - a} f\|_p` for
$`a \le n`, {lean}`f` of class $`C^{n+1}` and {lean}`e ∈ Vᗮ`. -/
theorem lpNorm_mixedIteratedFDeriv_fderiv_apply_le_of_mem_orthogonal {n a : ℕ} (ha : a ≤ n)
    {f : E → F} (hf : ContDiff ℝ (n + 1) f)
    (hm : MemLp (V.mixedIteratedFDeriv (n + 1) (a + 1) f) p μ) {e : E} (he : e ∈ Vᗮ) :
    lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y e)) p μ ≤
      ‖e‖ * lpNorm (V.mixedIteratedFDeriv (n + 1) (a + 1) f) p μ := by
  refine (lpNorm_mono_real (hm.norm.const_smul ‖e‖) fun x ↦
    V.norm_mixedIteratedFDeriv_fderiv_apply_le_of_mem_orthogonal ha hf.contDiffAt he).trans_eq ?_
  rw [lpNorm_const_smul_of_nonneg (norm_nonneg e), lpNorm_norm hm.aestronglyMeasurable]

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- *The $`L^p` norm of the full derivative is bounded by those of the mixed derivatives.* For
$`1 \le p` and {lean}`f` of class $`C^n` whose mixed derivatives of total order {lean}`n` are in
$`L^p`, $`D^n f` is in $`L^p` and
$`\|D^n f\|_p \le \sum_{a \le n} \binom{n}{a} \|\partial^{a, n - a} f\|_p`. -/
theorem memLp_iteratedFDeriv_and_lpNorm_le (hp : 1 ≤ p) {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ n f) (hm : ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) p μ) :
    MemLp (iteratedFDeriv ℝ n f) p μ ∧ lpNorm (iteratedFDeriv ℝ n f) p μ ≤
      ∑ a ∈ range (n + 1), (n.choose a : ℝ) * lpNorm (V.mixedIteratedFDeriv n a f) p μ := by
  have hm' (a : ℕ) (ha : a ∈ range (n + 1)) : MemLp (V.mixedIteratedFDeriv n a f) p μ :=
    hm a (Nat.lt_succ_iff.1 (mem_range.1 ha))
  set Ψ : E → ℝ := ∑ a ∈ range (n + 1), (n.choose a : ℝ) • fun x ↦ ‖V.mixedIteratedFDeriv n a f x‖
  have hΨm : MemLp Ψ p μ := memLp_finsetSum' _ fun a ha ↦ (hm' a ha).norm.const_smul _
  have hle (x : E) : ‖iteratedFDeriv ℝ n f x‖ ≤ Ψ x := by
    simpa [Ψ, Finset.sum_apply] using
      V.norm_iteratedFDeriv_le_sum_choose_mul_norm_mixedIteratedFDeriv hf.contDiffAt
  refine ⟨hΨm.of_le (hf.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    (.of_forall fun x ↦ (hle x).trans (le_abs_self _)), (lpNorm_mono_real hΨm hle).trans ?_⟩
  refine (lpNorm_sum_le (fun a ha ↦ (hm' a ha).norm.const_smul _) hp).trans_eq
    (sum_congr rfl fun a ha ↦ ?_)
  rw [lpNorm_const_smul_of_nonneg (Nat.cast_nonneg _), lpNorm_norm (hm' a ha).aestronglyMeasurable]

/-- *The $`L^p` norm of a mixed derivative with a normal last slot is bounded by those of the normal
derivatives.* For $`1 \le p`, $`a \le n`, {lean}`f` of class $`C^{n+1}` and an orthonormal basis
{lean}`b` of {lean}`V`,
$`\|\partial^{a, n + 1 - a} f\|_p \le \sum_i \|\partial^{a, n - a} (\partial_{b_i} f)\|_p`. No
integrability is assumed: if the left side is not in $`L^p`, its norm is $`0`. -/
theorem lpNorm_mixedIteratedFDeriv_succ_le_sum_of_le (hp : 1 ≤ p) {ι : Type*} [Fintype ι]
    {n a : ℕ} (ha : a ≤ n) {f : E → F} (hf : ContDiff ℝ (n + 1) f) (b : OrthonormalBasis ι ℝ V) :
    lpNorm (V.mixedIteratedFDeriv (n + 1) a f) p μ ≤
      ∑ i, lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y (b i))) p μ :=
  lpNorm_le_sum_lpNorm_of_ae_le_sum hp
    (fun i _ ↦ (V.continuous_mixedIteratedFDeriv
      ((hf.fderiv_right le_rfl).clm_apply contDiff_const) a).aestronglyMeasurable)
    (fun i _ ↦ .of_forall fun x ↦ (V.norm_mixedIteratedFDeriv_fderiv_apply_le_of_mem ha
      hf.contDiffAt (b i).property).trans_eq (by rw [Submodule.norm_coe, b.norm_eq_one, one_mul]))
    (.of_forall fun x ↦ V.norm_mixedIteratedFDeriv_succ_le_sum_of_le ha hf.contDiffAt b)

/-- *The $`L^p` norm of the horizontal mixed derivative is bounded by those of the horizontal
derivatives.* For $`1 \le p`, {lean}`f` of class $`C^{n+1}` and an orthonormal basis {lean}`c` of
{lean}`Vᗮ`, $`\|\partial^{n + 1, 0} f\|_p \le \sum_l \|\partial^{n, 0} (\partial_{c_l} f)\|_p`. No
integrability is assumed. -/
theorem lpNorm_mixedIteratedFDeriv_succ_succ_le_sum (hp : 1 ≤ p) {κ : Type*} [Fintype κ]
    {n : ℕ} {f : E → F} (hf : ContDiff ℝ (n + 1) f) (c : OrthonormalBasis κ ℝ Vᗮ) :
    lpNorm (V.mixedIteratedFDeriv (n + 1) (n + 1) f) p μ ≤
      ∑ l, lpNorm (V.mixedIteratedFDeriv n n (fun y ↦ fderiv ℝ f y (c l))) p μ :=
  lpNorm_le_sum_lpNorm_of_ae_le_sum hp
    (fun l _ ↦ (V.continuous_mixedIteratedFDeriv
      ((hf.fderiv_right le_rfl).clm_apply contDiff_const) n).aestronglyMeasurable)
    (fun l _ ↦ .of_forall fun x ↦ (V.norm_mixedIteratedFDeriv_fderiv_apply_le_of_mem_orthogonal
      le_rfl hf.contDiffAt (c l).property).trans_eq
        (by rw [Submodule.norm_coe, c.norm_eq_one, one_mul]))
    (.of_forall fun x ↦ V.norm_mixedIteratedFDeriv_succ_succ_le_sum hf.contDiffAt c)

/-! ### The mixed norm -/

/-- The *mixed semiclassical Sobolev norm* of order {lean}`j` at scale {lean}`h` along the normal
subspace {lean}`V`,

$`\|f\|_{j,h,V} = h^{-\dim V / 2} \sum_{n \le j} \sum_{a \le n} h^{n - a} \|\partial^{a, n - a} f\|_2`:

the $`L^2` norms of the mixed derivatives through total order {lean}`j`, each normal derivative
weighted by {lean}`h` and each horizontal one unweighted, against the volume normalized by the
normal volume $`h^{\dim V}`. For $`h > 0` it is the unweighted mixed norm of the normally dilated
field {lean}`f ∘ normalDilation V h`
({forward}`Submodule.mixedSemiclassicalSobolevNorm_eq_comp_normalDilation`).

The value is meaningful only when the mixed derivatives are in $`L^2`: {name}`lpNorm` is $`0` on a
function outside $`L^2`. -/
def mixedSemiclassicalSobolevNorm (j : ℕ) (h : ℝ) (f : E → F) : ℝ :=
  h ^ (-(finrank ℝ V : ℝ) / 2) * ∑ n ∈ range (j + 1), ∑ a ∈ range (n + 1),
    h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a f) 2 volume

/-- The defining formula of the mixed norm, valid at every scale {lean}`h`. -/
theorem mixedSemiclassicalSobolevNorm_def (j : ℕ) (h : ℝ) (f : E → F) :
    V.mixedSemiclassicalSobolevNorm j h f =
      h ^ (-(finrank ℝ V : ℝ) / 2) * ∑ n ∈ range (j + 1), ∑ a ∈ range (n + 1),
        h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a f) 2 volume :=
  (rfl)

/-- At scale one the mixed norm is the sum of the $`L^2` norms of the mixed derivatives through
total order {lean}`j`. -/
@[simp]
theorem mixedSemiclassicalSobolevNorm_one (j : ℕ) (f : E → F) :
    V.mixedSemiclassicalSobolevNorm j 1 f = ∑ n ∈ range (j + 1), ∑ a ∈ range (n + 1),
      lpNorm (V.mixedIteratedFDeriv n a f) 2 volume := by
  simp [mixedSemiclassicalSobolevNorm]

@[simp]
theorem mixedSemiclassicalSobolevNorm_zero (j : ℕ) (h : ℝ) :
    V.mixedSemiclassicalSobolevNorm j h (0 : E → F) = 0 := by
  simp [mixedSemiclassicalSobolevNorm]

theorem mixedSemiclassicalSobolevNorm_nonneg (j : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : E → F) :
    0 ≤ V.mixedSemiclassicalSobolevNorm j h f :=
  mul_nonneg (Real.rpow_nonneg hh _) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg hh _) lpNorm_nonneg)

/-- *The mixed norms increase with the order.* For $`h \ge 0` and $`k \le l`,
$`\|f\|_{k,h,V} \le \|f\|_{l,h,V}`. -/
theorem mixedSemiclassicalSobolevNorm_le_mixedSemiclassicalSobolevNorm_of_le {k l : ℕ}
    (hkl : k ≤ l) {h : ℝ} (hh : 0 ≤ h) (f : E → F) :
    V.mixedSemiclassicalSobolevNorm k h f ≤ V.mixedSemiclassicalSobolevNorm l h f :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hkl))
    fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hh _) lpNorm_nonneg)
    (Real.rpow_nonneg hh _)

/-- The mixed norm is invariant under negation. -/
@[simp]
theorem mixedSemiclassicalSobolevNorm_neg (j : ℕ) (h : ℝ) (f : E → F) :
    V.mixedSemiclassicalSobolevNorm j h (-f) = V.mixedSemiclassicalSobolevNorm j h f := by
  simp [mixedSemiclassicalSobolevNorm]

/-- *Homogeneity of the mixed norm.* $`\|c f\|_{j,h,V} = |c| \|f\|_{j,h,V}`. -/
theorem mixedSemiclassicalSobolevNorm_const_smul (j : ℕ) (h c : ℝ) (f : E → F) :
    V.mixedSemiclassicalSobolevNorm j h (c • f) =
      |c| * V.mixedSemiclassicalSobolevNorm j h f := by
  simp only [mixedSemiclassicalSobolevNorm, mixedIteratedFDeriv_const_smul, lpNorm_const_smul,
    coe_nnNorm, Real.norm_eq_abs, mul_sum]
  exact sum_congr rfl fun n _ ↦ sum_congr rfl fun a _ ↦ by ring

/-- *The triangle inequality for the mixed norm.* For {lean}`f`, {lean}`g` of class $`C^j`, the
mixed derivatives of {lean}`f` through total order {lean}`j` square integrable, and $`h \ge 0`,
$`\|f + g\|_{j,h,V} \le \|f\|_{j,h,V} + \|g\|_{j,h,V}`. -/
theorem mixedSemiclassicalSobolevNorm_add_le {j : ℕ} {f g : E → F} (hf : ContDiff ℝ j f)
    (hg : ContDiff ℝ j g) (hfm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2)
    {h : ℝ} (hh : 0 ≤ h) :
    V.mixedSemiclassicalSobolevNorm j h (f + g) ≤
      V.mixedSemiclassicalSobolevNorm j h f + V.mixedSemiclassicalSobolevNorm j h g := by
  rw [mixedSemiclassicalSobolevNorm, mixedSemiclassicalSobolevNorm, mixedSemiclassicalSobolevNorm,
    ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn ↦ ?_) (Real.rpow_nonneg hh _)
  have hn : n ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hn)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a ha ↦ ?_
  rw [← mul_add, V.mixedIteratedFDeriv_add (hf.of_le (by exact_mod_cast hn))
    (hg.of_le (by exact_mod_cast hn))]
  exact mul_le_mul_of_nonneg_left
    (lpNorm_add_le (hfm n hn a (Nat.lt_succ_iff.1 (mem_range.1 ha))) one_le_two) (pow_nonneg hh _)

/-- *The triangle inequality for finite sums.* For functions $`f(i)` of class $`C^j` whose mixed
derivatives through total order {lean}`j` are square integrable, and $`h \ge 0`,
$`\|\sum_{i \in s} f(i)\|_{j,h,V} \le \sum_{i \in s} \|f(i)\|_{j,h,V}`. -/
theorem mixedSemiclassicalSobolevNorm_sum_le {ι : Type*} (s : Finset ι) {j : ℕ} {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiff ℝ j (f i))
    (hfm : ∀ i ∈ s, ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a (f i)) 2) {h : ℝ}
    (hh : 0 ≤ h) :
    V.mixedSemiclassicalSobolevNorm j h (fun x ↦ ∑ i ∈ s, f i x) ≤
      ∑ i ∈ s, V.mixedSemiclassicalSobolevNorm j h (f i) := by
  simp only [mixedSemiclassicalSobolevNorm, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  rw [sum_comm]
  refine sum_le_sum fun n hn ↦ ?_
  have hn : n ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hn)
  rw [sum_comm]
  refine sum_le_sum fun a ha ↦ ?_
  rw [← mul_sum, V.mixedIteratedFDeriv_sum s fun i hi ↦ (hf i hi).of_le (by exact_mod_cast hn)]
  exact mul_le_mul_of_nonneg_left
    (lpNorm_sum_le (fun i hi ↦ hfm i hi n hn a (Nat.lt_succ_iff.1 (mem_range.1 ha))) one_le_two)
    (pow_nonneg hh _)

/-- *Translation invariance of the mixed norm.* $`\|f (\cdot - c)\|_{j,h,V} = \|f\|_{j,h,V}`. -/
@[simp]
theorem mixedSemiclassicalSobolevNorm_comp_sub (j : ℕ) (h : ℝ) (f : E → F) (c : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun x ↦ f (x - c)) =
      V.mixedSemiclassicalSobolevNorm j h f := by
  simp only [mixedSemiclassicalSobolevNorm, mixedIteratedFDeriv_comp_sub, lpNorm_comp_sub_right]

/-- *Invariance of the mixed norm under linear isometries.* For a linear isometry equivalence
{lean}`L : E ≃ₗᵢ[ℝ] E'` carrying the normal subspace {lean}`V` onto {lean}`W`,
$`\|f \circ L\|_{j,h,V} = \|f\|_{j,h,W}`. -/
theorem mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (L : E ≃ₗᵢ[ℝ] E') {W : Submodule ℝ E'} (hW : V.map (L.toLinearEquiv : E →ₗ[ℝ] E') = W)
    (j : ℕ) (h : ℝ) (f : E' → F) :
    V.mixedSemiclassicalSobolevNorm j h (f ∘ L) = W.mixedSemiclassicalSobolevNorm j h f := by
  subst hW
  have hL : MeasurePreserving L := L.measurePreserving
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hl (n a : ℕ) : lpNorm (V.mixedIteratedFDeriv n a (f ∘ L)) 2 volume =
      lpNorm ((V.map (L.toLinearEquiv : E →ₗ[ℝ] E')).mixedIteratedFDeriv n a f) 2 volume := by
    set G := (V.map (L.toLinearEquiv : E →ₗ[ℝ] E')).mixedIteratedFDeriv n a f
    -- Reading a multilinear map through `L` in every slot is an isometric embedding `Φ`.
    set Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E') F →
        ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F :=
      fun g ↦ g.compContinuousLinearMap fun _ ↦ (L : E →L[ℝ] E')
    have hΦ : Isometry Φ := AddMonoidHomClass.isometry_of_norm
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ (L : E →L[ℝ] E')) fun g ↦
        ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv g fun _ ↦ L
    have hG : V.mixedIteratedFDeriv n a (f ∘ L) = fun x ↦ Φ (G (L x)) :=
      funext fun x ↦ V.mixedIteratedFDeriv_comp_right L n a f x
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, hG,
      hΦ.eLpNorm_comp_of_map_zero (by ext; simp [Φ]) fun x ↦ G (L x),
      ← Function.comp_def G L, ← hme.eLpNorm_map_measure, hL.map_eq]
  simp only [mixedSemiclassicalSobolevNorm_def, hl, LinearEquiv.finrank_map_eq]

/-- *The mixed norm along the whole space is the isotropic semiclassical norm.* When every direction
is normal, $`\|f\|_{j,h,\top} = \|f\|_{j,h}` ({name}`TauCeti.semiclassicalSobolevNorm`). -/
@[simp]
theorem mixedSemiclassicalSobolevNorm_top (j : ℕ) (h : ℝ) (f : E → F) :
    (⊤ : Submodule ℝ E).mixedSemiclassicalSobolevNorm j h f =
      TauCeti.semiclassicalSobolevNorm j h f := by
  rw [mixedSemiclassicalSobolevNorm_def, TauCeti.semiclassicalSobolevNorm_def, finrank_top]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_range_succ', sum_eq_zero fun a ha ↦ ?_, zero_add]
  · simp [funext (mixedIteratedFDeriv_top_zero n f)]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at ha
    · simp [funext (mixedIteratedFDeriv_top_eq_zero_of_pos hn a.succ_pos f)]

/-- *Change of variables under the normal dilation.* Composing with the normal dilation by $`h > 0`
multiplies $`L^p` norms against an additive Haar measure by $`h^{-\dim V / p}`. The exponent is
$`-\dim V / p`, with $`p` converted to a real number by {name}`ENNReal.toReal`, which is $`0` at
$`p = 0` and $`p = \infty`, where the factor is thus $`1`. -/
theorem lpNorm_comp_normalDilation {G : Type*} [NormedAddCommGroup G] [μ.IsAddHaarMeasure]
    (u : E → G) {h : ℝ} (hh : 0 < h) :
    lpNorm (u ∘ V.normalDilation h) p μ =
      h ^ (-(finrank ℝ V : ℝ) / p.toReal) * lpNorm u p μ := by
  have hval : |(h ^ finrank ℝ V)⁻¹| ^ (1 / p).toReal = h ^ (-(finrank ℝ V : ℝ) / p.toReal) := by
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg hh.le,
      ← Real.rpow_mul hh.le, one_div, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [← V.coeFn_normalDilationEquiv hh.ne', Measure.lpNorm_comp_continuousLinearEquiv,
    V.det_normalDilationEquiv hh.ne', hval]

/-- *Integrability of the mixed derivatives under the normal dilation.* For $`t \ne 0` and an
additive Haar measure, the mixed derivative of order $`(a, n - a)` of {lean}`f ∘ normalDilation V t`
is in $`L^p` if and only if that of {lean}`f` is. -/
theorem memLp_mixedIteratedFDeriv_comp_normalDilation_iff [μ.IsAddHaarMeasure] (n a : ℕ)
    (f : E → F) {t : ℝ} (ht : t ≠ 0) :
    MemLp (V.mixedIteratedFDeriv n a (f ∘ V.normalDilation t)) p μ ↔
      MemLp (V.mixedIteratedFDeriv n a f) p μ := by
  -- The forward direction is the reverse one for the inverse dilation.
  have key (s : ℝ) (hs : s ≠ 0) (g : E → F) (hg : MemLp (V.mixedIteratedFDeriv n a g) p μ) :
      MemLp (V.mixedIteratedFDeriv n a (g ∘ V.normalDilation s)) p μ := by
    rw [V.mixedIteratedFDeriv_comp_normalDilation_of_ne_zero n a g hs,
      ← V.coeFn_normalDilationEquiv hs]
    exact (hg.comp_continuousLinearEquiv _).const_smul _
  refine ⟨fun hf ↦ ?_, key t ht f⟩
  have hid : (f ∘ V.normalDilation t) ∘ V.normalDilation t⁻¹ = f := by
    rw [← V.coeFn_normalDilationEquiv ht, ← V.coeFn_normalDilationEquiv (inv_ne_zero ht),
      ← V.normalDilationEquiv_symm ht, Function.comp_assoc, ContinuousLinearEquiv.self_comp_symm,
      Function.comp_id]
  have := key t⁻¹ (inv_ne_zero ht) _ hf
  rwa [hid] at this


/-- *The mixed norm is the unscaled mixed norm of the normally dilated field.* For $`h > 0`,
$`\|f\|_{j,h,V} = \|f \circ \operatorname{normalDilation}(V, h)\|_{j,1,V}`: in the normal coordinate
rescaled by {lean}`h`, each normal derivative gains the factor {lean}`h` of its weight and the
change of variables gains the volume normalization $`h^{-\dim V / 2}`. No smoothness of {lean}`f` is
needed. -/
theorem mixedSemiclassicalSobolevNorm_eq_comp_normalDilation (j : ℕ) (f : E → F) {h : ℝ}
    (hh : 0 < h) :
    V.mixedSemiclassicalSobolevNorm j h f =
      V.mixedSemiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h) := by
  rw [mixedSemiclassicalSobolevNorm_one, mixedSemiclassicalSobolevNorm, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [V.mixedIteratedFDeriv_comp_normalDilation_of_ne_zero n a f hh.ne',
    lpNorm_const_smul_of_nonneg (pow_nonneg hh.le _), V.lpNorm_comp_normalDilation _ hh,
    ENNReal.toReal_ofNat]
  ring

/-- *Comparison of scales.* For $`0 < h \le 1`, multiplying the mixed norm at scale {lean}`h` by
$`h^{\dim V / 2}` gives at most the unscaled mixed norm and at least $`h^j` times it:
$`h^j \|f\|_{j,1,V} \le h^{\dim V / 2} \|f\|_{j,h,V} \le \|f\|_{j,1,V}`. -/
theorem pow_mul_mixedSemiclassicalSobolevNorm_one_le_and_le (j : ℕ) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (f : E → F) :
    h ^ j * V.mixedSemiclassicalSobolevNorm j 1 f ≤
        h ^ ((finrank ℝ V : ℝ) / 2) * V.mixedSemiclassicalSobolevNorm j h f ∧
      h ^ ((finrank ℝ V : ℝ) / 2) * V.mixedSemiclassicalSobolevNorm j h f ≤
        V.mixedSemiclassicalSobolevNorm j 1 f := by
  have hnorm : h ^ ((finrank ℝ V : ℝ) / 2) * V.mixedSemiclassicalSobolevNorm j h f =
      ∑ n ∈ range (j + 1), ∑ a ∈ range (n + 1),
        h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a f) 2 volume := by
    rw [mixedSemiclassicalSobolevNorm, ← mul_assoc, ← Real.rpow_add hh, neg_div, add_neg_cancel,
      Real.rpow_zero, one_mul]
  rw [hnorm, mixedSemiclassicalSobolevNorm_one, mul_sum]
  refine ⟨sum_le_sum fun n hn ↦ ?_, sum_le_sum fun n _ ↦ sum_le_sum fun a _ ↦
    mul_le_of_le_one_left lpNorm_nonneg (pow_le_one₀ hh.le hh1)⟩
  rw [mul_sum]
  refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hh.le hh1 ?_) lpNorm_nonneg
  have := Nat.lt_succ_iff.1 (mem_range.1 hn)
  omega

/-- *At scale one the mixed norm controls the Sobolev norm.* For {lean}`f` of class $`C^j` whose
mixed derivatives through total order {lean}`j` are square integrable, the derivatives of {lean}`f`
through order {lean}`j` are square integrable and
$`\sum_{n \le j} \|D^n f\|_2 \le 2^j \|f\|_{j,1,V}`. -/
theorem memLp_iteratedFDeriv_and_semiclassicalSobolevNorm_one_le {j : ℕ} {f : E → F}
    (hf : ContDiff ℝ j f) (hm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) :
    (∀ n ≤ j, MemLp (iteratedFDeriv ℝ n f) 2) ∧
      TauCeti.semiclassicalSobolevNorm j 1 f ≤
        2 ^ j * V.mixedSemiclassicalSobolevNorm j 1 f := by
  have key (n : ℕ) (hn : n ≤ j) := V.memLp_iteratedFDeriv_and_lpNorm_le one_le_two
    (hf.of_le (by exact_mod_cast hn)) (hm n hn)
  refine ⟨fun n hn ↦ (key n hn).1, ?_⟩
  rw [TauCeti.semiclassicalSobolevNorm_one, mixedSemiclassicalSobolevNorm_one, mul_sum]
  refine sum_le_sum fun n hn ↦ (key n (Nat.lt_succ_iff.1 (mem_range.1 hn))).2.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg
  calc (n.choose a : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n a
    _ ≤ 2 ^ j := pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 (mem_range.1 hn))

/-- *At scale one the Sobolev norm controls the mixed norm.* For {lean}`f` whose derivatives through
order {lean}`j` are square integrable, $`\|f\|_{j,1,V} \le (j + 1) \sum_{n \le j} \|D^n f\|_2`. -/
theorem mixedSemiclassicalSobolevNorm_one_le_mul_semiclassicalSobolevNorm_one {j : ℕ} {f : E → F}
    (hm : ∀ n ≤ j, MemLp (iteratedFDeriv ℝ n f) 2) :
    V.mixedSemiclassicalSobolevNorm j 1 f ≤
      (j + 1) * TauCeti.semiclassicalSobolevNorm j 1 f := by
  rw [TauCeti.semiclassicalSobolevNorm_one, mixedSemiclassicalSobolevNorm_one, mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  have hn : n ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hn)
  calc ∑ a ∈ range (n + 1), lpNorm (V.mixedIteratedFDeriv n a f) 2 volume
      ≤ ∑ _a ∈ range (n + 1), lpNorm (iteratedFDeriv ℝ n f) 2 volume :=
        sum_le_sum fun a _ ↦ (lpNorm_mono_real (hm n hn).norm
          fun x ↦ V.norm_mixedIteratedFDeriv_le n a f x).trans_eq
            (lpNorm_norm (hm n hn).aestronglyMeasurable 2)
    _ ≤ (j + 1) * lpNorm (iteratedFDeriv ℝ n f) 2 volume := by
        rw [sum_const, card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg
        exact_mod_cast Nat.succ_le_succ hn

/-- *The mixed norm at scale {lean}`h` controls the Sobolev norm of the dilated field.* For $`h > 0`
and {lean}`u` of class $`C^j` whose mixed derivatives through total order {lean}`j` are square
integrable, the derivatives of {lean}`u ∘ normalDilation V h` through order {lean}`j` are square
integrable and
$`\sum_{n \le j} \|D^n (u \circ \operatorname{normalDilation}(V, h))\|_2 \le 2^j \|u\|_{j,h,V}`. -/
theorem memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le {j : ℕ}
    {u : E → F} (hu : ContDiff ℝ j u)
    (hum : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a u) 2) {h : ℝ} (hh : 0 < h) :
    (∀ n ≤ j, MemLp (iteratedFDeriv ℝ n (u ∘ V.normalDilation h)) 2) ∧
      TauCeti.semiclassicalSobolevNorm j 1 (u ∘ V.normalDilation h) ≤
        2 ^ j * V.mixedSemiclassicalSobolevNorm j h u := by
  rw [V.mixedSemiclassicalSobolevNorm_eq_comp_normalDilation j u hh]
  exact V.memLp_iteratedFDeriv_and_semiclassicalSobolevNorm_one_le
    (hu.comp (V.normalDilation h).contDiff) fun n hn a ha ↦
      (V.memLp_mixedIteratedFDeriv_comp_normalDilation_iff n a u hh.ne').2 (hum n hn a ha)

/-- *The Sobolev norm of the dilated field controls the mixed norm at scale {lean}`h`.* For $`h > 0`
and {lean}`φ` such that the derivatives of {lean}`φ ∘ normalDilation V h` through order {lean}`j`
are square integrable, the mixed derivatives of {lean}`φ` through total order {lean}`j` are square
integrable and
$`\|\varphi\|_{j,h,V} \le (j + 1) \sum_{n \le j} \|D^n (\varphi \circ \operatorname{normalDilation}(V, h))\|_2`.
-/
theorem memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation
    {j : ℕ} {φ : E → F} {h : ℝ} (hh : 0 < h)
    (hφ : ∀ n ≤ j, MemLp (iteratedFDeriv ℝ n (φ ∘ V.normalDilation h)) 2) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a φ) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h φ ≤
        (j + 1) * TauCeti.semiclassicalSobolevNorm j 1 (φ ∘ V.normalDilation h) := by
  refine ⟨fun n hn a _ ↦ (V.memLp_mixedIteratedFDeriv_comp_normalDilation_iff n a φ hh.ne').1
    (V.memLp_mixedIteratedFDeriv (hφ n hn) a), ?_⟩
  rw [V.mixedSemiclassicalSobolevNorm_eq_comp_normalDilation j φ hh]
  exact V.mixedSemiclassicalSobolevNorm_one_le_mul_semiclassicalSobolevNorm_one hφ

/-- *The Sobolev embedding for the mixed norms, uniformly in the scale.* If $`2j > \dim E`, there
is a constant $`C \ge 0` such that for every $`h > 0` and every real-valued function $`f` of class
$`C^j` whose mixed derivatives through total order {lean}`j` are square integrable,
$`|f(x)| \le C \|f\|_{j,h,V}` at every point. -/
theorem exists_norm_le_mul_mixedSemiclassicalSobolevNorm {j : ℕ} (hj : finrank ℝ E < 2 * j) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f : E → ℝ, ContDiff ℝ j f →
      (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) →
        ∀ x, ‖f x‖ ≤ C * V.mixedSemiclassicalSobolevNorm j h f := by
  obtain ⟨C, hC, hCf⟩ := TauCeti.exists_norm_le_mul_semiclassicalSobolevNorm (E := E) (F := ℝ) hj
  refine ⟨C * 2 ^ j, by positivity, fun h hh f hf hm x ↦ ?_⟩
  -- Read `f` in the normal coordinate rescaled by `h`.
  obtain ⟨hD, hle⟩ :=
    V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hf hm hh
  have hx : (f ∘ V.normalDilation h) ((V.normalDilationEquiv hh.ne').symm x) = f x := by
    rw [Function.comp_apply, ← normalDilationEquiv_apply _ hh.ne',
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← hx, mul_assoc]
  exact (hCf 1 one_pos _ (hf.comp (V.normalDilation h).contDiff) hD _).trans
    (mul_le_mul_of_nonneg_left hle hC)


/-- *A horizontal derivative is bounded on the mixed norms, without loss in the scale.* For
{lean}`f` of class $`C^{j+1}` whose mixed derivatives through total order $`j + 1` are square
integrable, a horizontal vector {lean}`e ∈ Vᗮ` and $`h \ge 0`,
$`\|\partial_e f\|_{j,h,V} \le \|e\| \|f\|_{j+1,h,V}`: horizontal derivatives are unscaled in the
mixed norms. -/
theorem mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem_orthogonal {j : ℕ} {f : E → F}
    (hf : ContDiff ℝ (j + 1) f)
    (hm : ∀ n ≤ j + 1, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) {h : ℝ} (hh : 0 ≤ h)
    {e : E} (he : e ∈ Vᗮ) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ fderiv ℝ f y e) ≤
      ‖e‖ * V.mixedSemiclassicalSobolevNorm (j + 1) h f := by
  -- Each term of order `(a, n - a)` on the left is bounded by `‖e‖` times the term of order
  -- `(a + 1, n - a)` on the right, which carries the same weight `h ^ (n - a)`.
  have hterm (n : ℕ) (hn : n ∈ range (j + 1)) (a : ℕ) (ha : a ∈ range (n + 1)) :
      h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y e)) 2 volume ≤
        ‖e‖ * (h ^ (n + 1 - (a + 1)) *
          lpNorm (V.mixedIteratedFDeriv (n + 1) (a + 1) f) 2 volume) := by
    have hn : n ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have ha : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [Nat.add_sub_add_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (V.lpNorm_mixedIteratedFDeriv_fderiv_apply_le_of_mem_orthogonal ha
        (hf.of_le (by exact_mod_cast Nat.succ_le_succ hn))
        (hm (n + 1) (by omega) (a + 1) (by omega)) he) (pow_nonneg hh _)
  rw [mixedSemiclassicalSobolevNorm, mixedSemiclassicalSobolevNorm, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  conv_rhs => rw [sum_range_succ', mul_add, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_)
    (mul_nonneg (norm_nonneg e) (sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hh _) lpNorm_nonneg))
  conv_rhs => rw [sum_range_succ', mul_add, mul_sum]
  exact le_add_of_le_of_nonneg (sum_le_sum fun a ha ↦ hterm n hn a ha)
    (mul_nonneg (norm_nonneg e) (mul_nonneg (pow_nonneg hh _) lpNorm_nonneg))

/-- *A normal derivative costs one factor of the scale.* For {lean}`f` of class $`C^{j+1}` whose
mixed derivatives through total order $`j + 1` are square integrable, a normal vector $`v \in V` and
$`h \ge 0`, $`h \|\partial_v f\|_{j,h,V} \le \|v\| \|f\|_{j+1,h,V}`: the operator $`h \partial_v` is
bounded from order $`j + 1` to order {lean}`j`, uniformly in {lean}`h`. -/
theorem mul_mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem {j : ℕ} {f : E → F}
    (hf : ContDiff ℝ (j + 1) f)
    (hm : ∀ n ≤ j + 1, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) {h : ℝ} (hh : 0 ≤ h)
    {v : E} (hv : v ∈ V) :
    h * V.mixedSemiclassicalSobolevNorm j h (fun y ↦ fderiv ℝ f y v) ≤
      ‖v‖ * V.mixedSemiclassicalSobolevNorm (j + 1) h f := by
  -- Each term of order `(a, n - a)` on the left, times `h`, is bounded by `‖v‖` times the term of
  -- order `(a, n + 1 - a)` on the right, which carries the weight `h ^ (n + 1 - a)`.
  have hterm (n : ℕ) (hn : n ∈ range (j + 1)) (a : ℕ) (ha : a ∈ range (n + 1)) :
      h * (h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y v)) 2 volume) ≤
        ‖v‖ * (h ^ (n + 1 - a) * lpNorm (V.mixedIteratedFDeriv (n + 1) a f) 2 volume) := by
    have hn : n ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have ha : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_comm ha, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (V.lpNorm_mixedIteratedFDeriv_fderiv_apply_le_of_mem ha
      (hf.of_le (by exact_mod_cast Nat.succ_le_succ hn)) (hm (n + 1) (by omega) a (by omega)) hv)
      (pow_nonneg hh _)
  rw [mixedSemiclassicalSobolevNorm, mixedSemiclassicalSobolevNorm, mul_left_comm,
    mul_left_comm ‖v‖]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  rw [mul_sum]
  conv_rhs => rw [sum_range_succ', mul_add, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_)
    (mul_nonneg (norm_nonneg v) (sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hh _) lpNorm_nonneg))
  rw [mul_sum]
  conv_rhs => rw [sum_range_succ _ (n + 1), mul_add, mul_sum]
  exact le_add_of_le_of_nonneg (sum_le_sum fun a ha ↦ hterm n hn a ha)
    (mul_nonneg (norm_nonneg v) (mul_nonneg (pow_nonneg hh _) lpNorm_nonneg))

/-- The weighted $`L^2` norms of the mixed derivatives of order $`n + 1` are bounded by those of
order {lean}`n` of the graph derivatives: a mixed derivative with a normal last slot gives up that
slot to some $`h \partial_{b_i}`, and the purely horizontal one gives up its last slot to some
$`\partial_{c_l}`. -/
private theorem sum_mul_lpNorm_mixedIteratedFDeriv_succ_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ Vᗮ) {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ (n + 1) f) {h : ℝ} (hh : 0 ≤ h) :
    ∑ a ∈ range (n + 1 + 1),
        h ^ (n + 1 - a) * lpNorm (V.mixedIteratedFDeriv (n + 1) a f) 2 volume
      ≤ ∑ i, h * ∑ a ∈ range (n + 1), h ^ (n - a) *
          lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y (b i))) 2 volume +
        ∑ l, ∑ a ∈ range (n + 1), h ^ (n - a) *
          lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y (c l))) 2 volume := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  refine add_le_add ?_ ((V.lpNorm_mixedIteratedFDeriv_succ_succ_le_sum one_le_two hf c).trans
    (sum_le_sum fun l _ ↦ ?_))
  · calc ∑ a ∈ range (n + 1),
          h ^ (n + 1 - a) * lpNorm (V.mixedIteratedFDeriv (n + 1) a f) 2 volume
        ≤ ∑ a ∈ range (n + 1), ∑ i, h * (h ^ (n - a) *
            lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y (b i))) 2 volume) := by
          refine sum_le_sum fun a ha ↦ ?_
          have ha : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
          rw [Nat.sub_add_comm ha, pow_succ', ← mul_sum, mul_assoc, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (V.lpNorm_mixedIteratedFDeriv_succ_le_sum_of_le one_le_two ha hf b)
            (pow_nonneg hh _)) hh
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
  · -- The horizontal term is the term `a = n` of the norm of `∂_{cₗ} f`.
    have := single_le_sum (f := fun a ↦ h ^ (n - a) *
        lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y (c l))) 2 volume)
      (fun a _ ↦ mul_nonneg (pow_nonneg hh _) lpNorm_nonneg) (self_mem_range_succ n)
    simpa only [Nat.sub_self, pow_zero, one_mul] using this

/-- *The order $`j + 1` from the graph derivatives.* For orthonormal bases {lean}`b` of {lean}`V`
and {lean}`c` of {lean}`Vᗮ`, {lean}`f` of class $`C^{j+1}` and $`h \ge 0`,

$`\|f\|_{j+1,h,V} \le \|f\|_{0,h,V} + \sum_i \|h \partial_{b_i} f\|_{j,h,V} + \sum_l \|\partial_{c_l} f\|_{j,h,V}`:

the scaled normal derivatives $`h \partial_{b_i}` and the unscaled horizontal derivatives
$`\partial_{c_l}` raise the order of the mixed norms by one. No integrability is assumed: a mixed
derivative outside $`L^2` contributes $`0` to the left side. -/
theorem mixedSemiclassicalSobolevNorm_succ_le_add_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ Vᗮ) {j : ℕ} {f : E → F}
    (hf : ContDiff ℝ (j + 1) f) {h : ℝ} (hh : 0 ≤ h) :
    V.mixedSemiclassicalSobolevNorm (j + 1) h f ≤ V.mixedSemiclassicalSobolevNorm 0 h f +
      ∑ i, V.mixedSemiclassicalSobolevNorm j h (h • fun y ↦ fderiv ℝ f y (b i)) +
      ∑ l, V.mixedSemiclassicalSobolevNorm j h (fun y ↦ fderiv ℝ f y (c l)) := by
  set ρ := h ^ (-(finrank ℝ V : ℝ) / 2)
  -- The weighted `L²` norms of the mixed derivatives of order `n` of `∂_{bᵢ} f` and `∂_{cₗ} f`.
  set A : ι → ℕ → ℝ := fun i n ↦ ∑ a ∈ range (n + 1),
    h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y (b i))) 2 volume
  set B : κ → ℕ → ℝ := fun l n ↦ ∑ a ∈ range (n + 1),
    h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a (fun y ↦ fderiv ℝ f y (c l))) 2 volume
  have hnorm (g : E → F) : V.mixedSemiclassicalSobolevNorm j h g = ρ * ∑ n ∈ range (j + 1),
      ∑ a ∈ range (n + 1), h ^ (n - a) * lpNorm (V.mixedIteratedFDeriv n a g) 2 volume :=
    mixedSemiclassicalSobolevNorm_def V j h g
  simp only [mixedSemiclassicalSobolevNorm_const_smul, abs_of_nonneg hh]
  simp only [hnorm]
  -- Split off the order `0`, then bound each order `n + 1 ≤ j + 1` by the graph derivatives.
  rw [mixedSemiclassicalSobolevNorm_def, mixedSemiclassicalSobolevNorm_def, sum_range_succ',
    mul_add, add_comm]
  simp only [zero_add, range_one, sum_singleton, add_assoc]
  refine add_le_add le_rfl ?_
  calc ρ * ∑ n ∈ range (j + 1), ∑ a ∈ range (n + 1 + 1),
        h ^ (n + 1 - a) * lpNorm (V.mixedIteratedFDeriv (n + 1) a f) 2 volume
      ≤ ρ * ∑ n ∈ range (j + 1), (∑ i, h * A i n + ∑ l, B l n) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun n hn ↦
          sum_mul_lpNorm_mixedIteratedFDeriv_succ_le V b c
            (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.1 (mem_range.1 hn))))
            hh) (Real.rpow_nonneg hh _)
    _ = ∑ i, h * (ρ * ∑ n ∈ range (j + 1), A i n) +
          ∑ l, ρ * ∑ n ∈ range (j + 1), B l n := by
        rw [sum_add_distrib, mul_add, sum_comm, sum_comm (s := range (j + 1))]
        simp only [mul_sum]
        congr 1
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun n _ ↦ by ring

/-! ### Multiplication estimates -/

/-- *The algebra estimate for the mixed norms, uniformly in the scale.* If $`2j > \dim E`, there is
a constant $`C \ge 0` such that for every $`h > 0` and all real-valued $`f`, $`g` of class $`C^j`
whose mixed derivatives through total order {lean}`j` are square integrable, the mixed derivatives
of $`f g` through total order {lean}`j` are square integrable and
$`\|f g\|_{j,h,V} \le C \|f\|_{j,h,V} \|g\|_{j,h,V}`. -/
theorem exists_mixedSemiclassicalSobolevNorm_mul_le {j : ℕ} (hj : finrank ℝ E < 2 * j) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f g : E → ℝ, ContDiff ℝ j f → ContDiff ℝ j g →
      (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) →
      (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a g) 2) →
      (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a (f * g)) 2) ∧
        V.mixedSemiclassicalSobolevNorm j h (f * g) ≤
          C * V.mixedSemiclassicalSobolevNorm j h f * V.mixedSemiclassicalSobolevNorm j h g := by
  obtain ⟨C, hC, hCfg⟩ := TauCeti.exists_semiclassicalSobolevNorm_mul_le (E := E) hj
  refine ⟨(j + 1) * 4 ^ j * C, by positivity, fun h hh f g hf hg hfm hgm ↦ ?_⟩
  -- In the normal coordinate rescaled by `h` the mixed norm at scale one is equivalent to the
  -- Sobolev norm, where the algebra estimate holds; the product of the dilated fields is the
  -- dilated product.
  set δ := V.normalDilation h
  obtain ⟨hfD, hfle⟩ :=
    V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hf hfm hh
  obtain ⟨hgD, hgle⟩ :=
    V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hg hgm hh
  obtain ⟨hfgD, hfgle⟩ := hCfg 1 one_pos _ _ (hf.comp δ.contDiff) (hg.comp δ.contDiff) hfD hgD
  obtain ⟨hfgm, hle⟩ :=
    V.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation
      (φ := f * g) hh (Pi.mul_comp f g δ ▸ hfgD)
  refine ⟨hfgm, hle.trans ?_⟩
  rw [Pi.mul_comp]
  have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  calc _ ≤ (j + 1) * (C * (2 ^ j * V.mixedSemiclassicalSobolevNorm j h f) *
          (2 ^ j * V.mixedSemiclassicalSobolevNorm j h g)) := by
        refine mul_le_mul_of_nonneg_left (hfgle.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hfle hC) hgle
          (TauCeti.semiclassicalSobolevNorm_nonneg j zero_le_one _) ?_)) (by positivity)
        exact mul_nonneg hC (mul_nonneg (by positivity)
          (V.mixedSemiclassicalSobolevNorm_nonneg j hh.le _))
    _ = _ := by rw [h4]; ring

section Multiplier

variable {j : ℕ} {h B : ℝ}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A bound {lean}`B` on the scaled mixed derivatives $`h^{n - a} \|\partial^{a, n - a} g\|` for
$`a \le n \le j` is nonnegative, since at order zero it bounds $`\|g\|`. -/
theorem nonneg_of_forall_pow_mul_norm_mixedIteratedFDeriv_le {g : E → F}
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a g x‖ ≤ B) : 0 ≤ B := by
  have := hB 0 (Nat.zero_le j) 0 le_rfl 0
  rw [Nat.sub_self, pow_zero, one_mul] at this
  exact (norm_nonneg _).trans this

/-- Let {lean}`g` be of class $`C^j` with mixed bounds $`h^{n - a} \|\partial^{a, n - a} g\| \le B`
for $`a \le n \le j`, and $`\delta` the normal dilation by $`h > 0`. If the isotropic scale-one
bounds $`\|\partial^i (g \circ \delta)\| \le 2^j B` give
$`\|\varphi \circ \delta\|_{j,1} \le (j + 1) 2^j (2^j B) \|u \circ \delta\|_{j,1}`, then
$`\|\varphi\|_{j,h,V} \le (j + 1)^2 8^j B \|u\|_{j,h,V}`. -/
private theorem memLp_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation
    {G G' G'' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] [NormedAddCommGroup G''] [NormedSpace ℝ G''] {g : E → G''} {u : E → G}
    {φ : E → G'} (hg : ContDiff ℝ j g)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a g x‖ ≤ B)
    (hu : ContDiff ℝ j u) (hum : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a u) 2)
    (hh : 0 < h)
    (hφ : (∀ i ≤ j, MemLp (iteratedFDeriv ℝ i (u ∘ V.normalDilation h)) 2) →
      (∀ i ≤ j, ∀ x, 1 ^ i * ‖iteratedFDeriv ℝ i (g ∘ V.normalDilation h) x‖ ≤ 2 ^ j * B) →
      (∀ i ≤ j, MemLp (iteratedFDeriv ℝ i (φ ∘ V.normalDilation h)) 2) ∧
        TauCeti.semiclassicalSobolevNorm j 1 (φ ∘ V.normalDilation h) ≤
          (j + 1) * 2 ^ j * (2 ^ j * B) *
            TauCeti.semiclassicalSobolevNorm j 1 (u ∘ V.normalDilation h)) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a φ) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h φ ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j h u := by
  obtain ⟨huD, hule⟩ :=
    V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hu hum hh
  have hB0 : 0 ≤ B := V.nonneg_of_forall_pow_mul_norm_mixedIteratedFDeriv_le hB
  obtain ⟨hφD, hφle⟩ := hφ huD fun i hi x ↦ by
    rw [one_pow, one_mul]
    exact (V.norm_iteratedFDeriv_comp_normalDilation_le (hg.of_le (by exact_mod_cast hi)) hh.le
      fun a ha ↦ hB i hi a ha _).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hB0)
  obtain ⟨hφm, hle⟩ :=
    V.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation hh hφD
  refine ⟨hφm, hle.trans ?_⟩
  have h8 : (8 : ℝ) ^ j = 2 ^ j * 2 ^ j * 2 ^ j := by rw [← mul_pow, ← mul_pow]; norm_num
  calc _ ≤ (j + 1) * ((j + 1) * 2 ^ j * (2 ^ j * B) * (2 ^ j *
          V.mixedSemiclassicalSobolevNorm j h u)) :=
        mul_le_mul_of_nonneg_left (hφle.trans (mul_le_mul_of_nonneg_left hule (by positivity)))
          (by positivity)
    _ = _ := by rw [h8]; ring

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- *Multipliers with mixed semiclassical bounds.* Let {lean}`g` be a scalar function of class
$`C^j` whose mixed derivatives satisfy $`h^{n - a} \|\partial^{a, n - a} g\| \le B` everywhere for
$`a \le n \le j`, such as a cutoff or a gauge transformation varying on the scale {lean}`h` in the
normal directions and on the scale one in the horizontal directions (along the tube). For $`h > 0`
and {lean}`f` of class $`C^j` whose mixed derivatives through total order {lean}`j` are square
integrable, the mixed derivatives of $`g \cdot f` through total order {lean}`j` are square
integrable and

$`\|g \cdot f\|_{j,h,V} \le (j + 1)^2 8^j B \|f\|_{j,h,V}`.

The constant depends only on {lean}`j` and {lean}`B`, not on {lean}`h`, {lean}`V` or the target. -/
theorem mixedSemiclassicalSobolevNorm_smul_le_of_le_left {g : E → 𝕜} {f : E → F}
    (hg : ContDiff ℝ j g) (hf : ContDiff ℝ j f)
    (hfm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a g x‖ ≤ B) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a fun y ↦ g y • f y) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h (fun y ↦ g y • f y) ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j h f :=
  V.memLp_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation hg hB hf hfm hh
    fun hD ↦ TauCeti.semiclassicalSobolevNorm_smul_le_of_le_left
      (hg.comp (V.normalDilation h).contDiff) (hf.comp (V.normalDilation h).contDiff) hD one_pos

/-- *Multiplication by a function with mixed semiclassical bounds.* Let {lean}`f` be of class $`C^j`
with $`h^{n - a} \|\partial^{a, n - a} f\| \le B` everywhere for $`a \le n \le j`. For $`h > 0` and
a scalar function {lean}`g` of class $`C^j` whose mixed derivatives through total order {lean}`j`
are square integrable, the mixed derivatives of $`g \cdot f` through total order {lean}`j` are
square integrable and

$`\|g \cdot f\|_{j,h,V} \le (j + 1)^2 8^j B \|g\|_{j,h,V}`. -/
theorem mixedSemiclassicalSobolevNorm_smul_le_of_le_right {g : E → 𝕜} {f : E → F}
    (hg : ContDiff ℝ j g) (hf : ContDiff ℝ j f)
    (hgm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a g) 2) (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a f x‖ ≤ B) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a fun y ↦ g y • f y) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h (fun y ↦ g y • f y) ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j h g :=
  V.memLp_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation hf hB hg hgm hh
    fun hD ↦ TauCeti.semiclassicalSobolevNorm_smul_le_of_le_right
      (hg.comp (V.normalDilation h).contDiff) (hf.comp (V.normalDilation h).contDiff) hD one_pos

/-- *Operator-valued multipliers with mixed semiclassical bounds.* Let {lean}`A : E → F →L[ℝ] G` be
of class $`C^j` with $`h^{n - a} \|\partial^{a, n - a} A\| \le B` everywhere for $`a \le n \le j`,
such as a change of frame of a vector bundle over a tube. For $`h > 0` and {lean}`f` of class $`C^j`
whose mixed derivatives through total order {lean}`j` are square integrable, the mixed derivatives
of {lean}`fun y ↦ A y (f y)` through total order {lean}`j` are square integrable and

$`\|A f\|_{j,h,V} \le (j + 1)^2 8^j B \|f\|_{j,h,V}`. -/
theorem mixedSemiclassicalSobolevNorm_clm_apply_le_of_le_left {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {A : E → F →L[ℝ] G} {f : E → F} (hA : ContDiff ℝ j A)
    (hf : ContDiff ℝ j f) (hfm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2)
    (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a A x‖ ≤ B) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a fun y ↦ A y (f y)) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h (fun y ↦ A y (f y)) ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j h f :=
  V.memLp_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation hA hB hf hfm hh
    fun hD ↦ TauCeti.semiclassicalSobolevNorm_clm_apply_le_of_le_left
      (hA.comp (V.normalDilation h).contDiff) (hf.comp (V.normalDilation h).contDiff) hD one_pos

end Multiplier

section Gauge

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {j : ℕ} {h B : ℝ}

open ComplexConjugate in
/-- *Gauge equivalence of the mixed norms.* Let {lean}`u` be a gauge transformation of class $`C^j`,
a function with $`\|u\| = 1` everywhere, whose mixed derivatives satisfy
$`h^{n - a} \|\partial^{a, n - a} u\| \le B` for $`a \le n \le j`, with $`h > 0`. For {lean}`f` of
class $`C^j` such that the mixed derivatives of $`u \cdot f` through total order {lean}`j` are
square integrable, so are those of {lean}`f`, and

$`\|f\|_{j,h,V} \le (j + 1)^2 8^j B \|u \cdot f\|_{j,h,V}`.

Together with {name}`Submodule.mixedSemiclassicalSobolevNorm_smul_le_of_le_left`, gauge
transformations with mixed semiclassical bounds preserve the mixed norms up to a constant depending
only on {lean}`j` and {lean}`B`. -/
theorem mixedSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one {u : E → 𝕜} {f : E → F}
    (hu : ContDiff ℝ j u) (hu1 : ∀ x, ‖u x‖ = 1) (hf : ContDiff ℝ j f)
    (hufm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a fun y ↦ u y • f y) 2)
    (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a u x‖ ≤ B) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h f ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u y • f y) := by
  -- The inverse gauge is the conjugate `ū`, whose mixed derivatives have the norms of those
  -- of `u`.
  have hu' : ContDiff ℝ j fun y ↦ conj (u y) := by
    simpa [Function.comp_def] using (RCLike.conjCLE (K := 𝕜)).contDiff.comp hu
  have hB' (n : ℕ) (hn : n ≤ j) (a : ℕ) (ha : a ≤ n) (x : E) :
      h ^ (n - a) * ‖V.mixedIteratedFDeriv n a (fun y ↦ conj (u y)) x‖ ≤ B := by
    have e := V.norm_mixedIteratedFDeriv_comp_left (RCLike.conjLIE (K := 𝕜)) n a u x
    simp only [Function.comp_def, RCLike.conjLIE_apply] at e
    rw [e]
    exact hB n hn a ha x
  have hinv : (fun y ↦ conj (u y) • u y • f y) = f := by
    ext y
    rw [smul_smul, RCLike.conj_mul, hu1, RCLike.ofReal_one, one_pow, one_smul]
  simpa only [hinv] using V.mixedSemiclassicalSobolevNorm_smul_le_of_le_left
    (f := fun y ↦ u y • f y) hu' (hu.smul hf) hufm hh hB'

end Gauge

end Submodule
