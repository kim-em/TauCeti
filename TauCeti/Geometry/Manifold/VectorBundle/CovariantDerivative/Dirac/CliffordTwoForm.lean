/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clifford two-form of a section and its divergence

Let $`V` be a bundle of real inner product spaces over a Riemannian manifold $`M`, with a Clifford
multiplication $`c(x) : T_x M \to \operatorname{End}(V(x))` and a field $`J` of endomorphisms of
$`V`, such as multiplication by $`i` on the spinor bundle of a $`\operatorname{Spin}^c` structure.
To a section $`\psi` of $`V` this file attaches the field of bilinear forms on the tangent spaces

$`\sigma_{\psi}(u, w) = \langle \psi, c(u) c(w) J \psi \rangle`

({forward}`TauCeti.cliffordTwoForm`). When $`c` satisfies the Clifford relation
$`c(v)^2 = -\langle v, v \rangle` and $`J` is skew-adjoint, $`\sigma_{\psi}` is alternating
({forward}`TauCeti.cliffordTwoForm_apply_swap`). On the positive spinors of a
$`\operatorname{Spin}^c` structure on a four-manifold, with $`J` multiplication by $`i`, it is the
quadratic map $`q` of the Seiberg–Witten curvature equation $`F_A^+ = q(\psi) + \eta`, read on
two-forms: for orthonormal $`u` and $`w` the Clifford map $`C(i\alpha) = i c_2(\alpha)` sends
$`u \land w` to $`i c(u) c(w) = c(u) c(w) J`, so
$`\sigma_{\psi}(u, w) = 4 \langle q(\psi), u \land w \rangle` by
$`\langle q(\psi), \alpha \rangle = \operatorname{Re} \langle \psi, C(i\alpha) \psi \rangle / 4`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.QuadraticTwoForm")}`TauCeti.SeibergWitten.inner_quadraticTwoForm_eq_re_inner`).

*The covariant derivative.* Let $`\nabla` be a metric connection on $`V`, compatible with $`c` and a
connection $`\nabla^T` on the tangent bundle ({name}`CovariantDerivative.IsCliffordCompatibleAt`),
and let $`J` be parallel. Then the covariant derivative of $`\sigma_{\psi}` for $`\nabla^T`
({name}`CovariantDerivative.derivBilinearTensor`) sees only the derivative of $`\psi`:

$`(\nabla_v \sigma_{\psi})(u, w) = \langle \nabla_v \psi, c(u) c(w) J \psi \rangle + \langle \psi, c(u) c(w) J \nabla_v \psi \rangle`

({forward}`CovariantDerivative.derivBilinearTensor_cliffordTwoForm`). No condition on $`\nabla^T` is
needed: the terms in $`\nabla^T u` and $`\nabla^T w` cancel by Clifford compatibility.

*The divergence.* If moreover $`c` satisfies the Clifford relation at $`x`, each $`c(v)` and $`J`
are skew-adjoint there and $`J` commutes with $`c`, then the divergence
$`(\operatorname{div} \sigma_{\psi})(a) = \sum_i (\nabla_{e_i} \sigma_{\psi})(e_i, a)`
({name}`CovariantDerivative.divergenceBilinearTensor`) is

$`(\operatorname{div} \sigma_{\psi})(a) = -2 \langle D \psi, c(a) J \psi \rangle + 2 \langle \nabla_a \psi, J \psi \rangle`

({forward}`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm`), where $`D` is the Dirac
operator of $`(\nabla, c)` ({name}`CovariantDerivative.diracOperator`). The first term collects the
Clifford contraction $`\sum_i c(e_i) \nabla_{e_i} \psi` of the derivative; the second is what the
Clifford relation $`c(e_i) c(a) + c(a) c(e_i) = -2 \langle e_i, a \rangle` leaves over. At a
solution of the Dirac equation the divergence of $`\sigma_{\psi}` is therefore the current
$`2 \langle \nabla \psi, J \psi \rangle`
({forward}`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero`),
which involves only the first derivative of $`\psi`, and it is bounded by
$`2 \|J\| \|\nabla_a \psi\| \|\psi\|`
({forward}`CovariantDerivative.abs_divergenceBilinearTensor_cliffordTwoForm_le_of_diracOperator_eq_zero`).

This is the identity by which the Seiberg–Witten equations control the divergence of the curvature.
Over a four-manifold the divergence of the curvature of a connection is twice that of its self-dual
part
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.SelfDual")}`CovariantDerivative.IsMetricCompatible.sum_derivCurvatureTensor_eq_two_smul_sum_hom_hom`).
For a solution of $`D_A \psi = 0` and $`F_A^+ = q(\psi) + \eta`, the curvature equation turns this
into the divergence of $`q(\psi) + \eta`, and the identity above computes the divergence of
$`q(\psi)` from $`\nabla\psi` and $`\psi` alone, with no second derivative: this is the second-order
equation of Seiberg–Witten theory expressing $`d^* F_A` through the current of $`\psi`. Bounds on
the divergence of the curvature of this form are the divergence hypotheses of Taubes's gradient
bound
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock")}`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`).

## Main definitions

* {forward}`TauCeti.cliffordTwoForm`, for $`c`, $`J` and $`\psi`: the field of bilinear forms
  $`(u, w) \mapsto \langle \psi, c(u) c(w) J \psi \rangle`.

## Main results

* {forward}`TauCeti.cliffordTwoForm_apply_swap`: $`\sigma_{\psi}` is alternating.
* {forward}`CovariantDerivative.derivBilinearTensor_cliffordTwoForm`: the covariant derivative of
  $`\sigma_{\psi}`.
* {forward}`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm`: its divergence,
  $`-2 \langle D \psi, c(a) J \psi \rangle + 2 \langle \nabla_a \psi, J \psi \rangle`.
* {forward}`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero`
  and
  {forward}`CovariantDerivative.abs_divergenceBilinearTensor_cliffordTwoForm_le_of_diracOperator_eq_zero`:
  at a solution of the Dirac equation the divergence is the current
  $`2 \langle \nabla_a \psi, J \psi \rangle`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J : Π y : M, V y →L[ℝ] V y}
  {ψ : Π y : M, V y}

namespace TauCeti

variable (c J ψ) in
/-- The *Clifford two-form* of a section {lean}`ψ` of a bundle with a Clifford multiplication
{lean}`c` and a field of endomorphisms {lean}`J`: the field of bilinear forms
$`(u, w) \mapsto \langle \psi, c(u) c(w) J \psi \rangle` on the tangent spaces. For the positive
spinors of a $`\operatorname{Spin}^c` structure on a four-manifold, with {lean}`J` multiplication by
$`i`, it is $`4` times the quadratic map $`q(\psi)` of the Seiberg–Witten curvature equation, read
on two-forms. -/
def cliffordTwoForm (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  letI (z : M) : IsNormableSpace ℝ (TangentSpace I z) := instIsNormableSpaceTangentSpace I z
  ((ContinuousLinearMap.compL ℝ (TangentSpace I y) (V y) ℝ (innerSL ℝ (ψ y))).comp
    ((ContinuousLinearMap.compL ℝ (TangentSpace I y) (V y) (V y)).flip
      ((c y).flip (J y (ψ y))))).comp (c y)

@[simp]
theorem cliffordTwoForm_apply (y : M) (u w : TangentSpace I y) :
    cliffordTwoForm c J ψ y u w = ⟪ψ y, c y u (c y w (J y (ψ y)))⟫ :=
  (rfl)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- *The Clifford two-form is alternating.* If {lean}`c` satisfies the Clifford relation
$`c(v)^2 = -\langle v, v \rangle` at {lean}`y` and {lean}`J` is skew-adjoint there, then
$`\sigma_{\psi}(w, u) = -\sigma_{\psi}(u, w)`: the symmetric part
$`c(u) c(w) + c(w) c(u) = -2 \langle u, w \rangle` pairs {lean}`ψ` with $`J \psi`, which is
orthogonal to {lean}`ψ`. -/
theorem cliffordTwoForm_apply_swap {y : M}
    (hcl : ∀ (v : TangentSpace I y) (s : V y), c y v (c y v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ s t : V y, ⟪J y s, t⟫ = -⟪s, J y t⟫) (u w : TangentSpace I y) :
    cliffordTwoForm c J ψ y w u = -cliffordTwoForm c J ψ y u w := by
  have hJ : ⟪ψ y, J y (ψ y)⟫ = 0 := inner_self_apply_eq_zero_of_skew hJskew (ψ y)
  have h := (c y).apply_apply_add_swap_eq_neg_two_inner hcl w u (J y (ψ y))
  rw [cliffordTwoForm_apply, cliffordTwoForm_apply, eq_neg_iff_add_eq_zero, ← inner_add_right, h,
    inner_smul_right, hJ, mul_zero]

end TauCeti

namespace CovariantDerivative

open TauCeti

variable [IsManifold I 2 M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V}
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I] in
/-- The Clifford two-form pairs vector fields differentiable at {lean}`x` to a function
differentiable at {lean}`x`, when {lean}`ψ` and {lean}`J` are differentiable at {lean}`x` and
Clifford multiplication carries differentiable vector fields and sections to differentiable
sections. This is the condition under which its covariant derivative
{name}`CovariantDerivative.derivBilinearTensor` is defined. -/
theorem _root_.TauCeti.mdifferentiableAt_cliffordTwoForm_apply (hψ : MDiffAt (T% ψ) x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ cliffordTwoForm c J ψ y (Y y) (Z y)) x := by
  simp only [cliffordTwoForm_apply]
  exact MDifferentiableAt.inner_bundle (IB := I) (F := F) (E := V) (b := id) hψ
    (hcd hY (hcd hZ (hJs.clm_bundle_apply hψ)))

variable (hcov : cov.IsMetricCompatible) (hcomp : cov.IsCliffordCompatibleAt covT c x)
  (hψ : MDiffAt (T% ψ) x)
  (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
  (hJpar : cov.hom cov J x = 0)
include hcov hcomp hψ hcd hJs hJpar

/-- *The covariant derivative of the Clifford two-form.* Let $`\nabla` be a metric connection on
{lean}`V`, Clifford compatible at {lean}`x` with {lean}`c` and a connection $`\nabla^T` on the
tangent bundle, and let {lean}`J` be parallel at {lean}`x`. Then the covariant derivative of
$`\sigma_{\psi}(u, w) = \langle \psi, c(u) c(w) J \psi \rangle` for $`\nabla^T` is
$`(\nabla_v \sigma_{\psi})(u, w) = \langle \nabla_v \psi, c(u) c(w) J \psi \rangle + \langle \psi, c(u) c(w) J \nabla_v \psi \rangle`
at {lean}`x`. -/
theorem derivBilinearTensor_cliffordTwoForm (v u w : TangentSpace I x) :
    covT.derivBilinearTensor (cliffordTwoForm c J ψ) x u w v =
      ⟪cov ψ x v, c x u (c x w (J x (ψ x)))⟫ + ⟪ψ x, c x u (c x w (J x (cov ψ x v)))⟫ := by
  set Y := extend E u
  set Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hJψ := hJs.clm_bundle_apply hψ
  have hcZ := hcd hZ hJψ
  have h := covT.derivBilinearTensor_apply
    (fun _ _ hY' hZ' ↦ mdifferentiableAt_cliffordTwoForm_apply hψ hcd hJs hY' hZ') hY hZ v
  simp only [Y, Z, extend_apply_self] at h
  rw [h]
  -- Differentiate `⟪ψ, c(Y) c(Z) J ψ⟫` by the metric and the Clifford Leibniz rules.
  have hmetric := hcov.mvfderiv_inner_eq (fun _ ↦ v) hψ (hcd hY hcZ)
  have hJ := covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJs hψ hJpar v
  simp only [cliffordTwoForm_apply, hmetric, hcomp.leibniz hY hcZ, hcomp.leibniz hZ hJψ, hJ,
    extend_apply_self, map_add, inner_add_right, Y, Z]
  ring

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (hskew : ∀ (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hJskew : ∀ s t : V x, ⟪J x s, t⟫ = -⟪s, J x t⟫)
  (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
include hskew hcl hJskew hJc

/-- *The divergence of the Clifford two-form.* Under the hypotheses of
{name}`CovariantDerivative.derivBilinearTensor_cliffordTwoForm`, let moreover {lean}`c` satisfy the
Clifford relation $`c(v)^2 = -\langle v, v \rangle` at {lean}`x`, let each $`c(v)` and {lean}`J` be
skew-adjoint at {lean}`x`, and let {lean}`J` commute with {lean}`c` there. Then the divergence of
$`\sigma_{\psi}` ({name}`CovariantDerivative.divergenceBilinearTensor`) is

$`(\operatorname{div} \sigma_{\psi})(a) = -2 \langle D \psi, c(a) J \psi \rangle + 2 \langle \nabla_a \psi, J \psi \rangle`,

where $`D` is the Dirac operator of $`(\nabla, c)`. -/
theorem divergenceBilinearTensor_cliffordTwoForm (a : TangentSpace I x) :
    covT.divergenceBilinearTensor (cliffordTwoForm c J ψ) x a =
      -2 * ⟪cov.diracOperator c ψ x, c x a (J x (ψ x))⟫ + 2 * ⟪cov ψ x a, J x (ψ x)⟫ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  simp only [divergenceBilinearTensor_apply_eq_sum covT _ b a,
    derivBilinearTensor_cliffordTwoForm covT hcov hcomp hψ hcd hJs hJpar, Finset.sum_add_distrib]
  -- In the terms with `∇ψ` in the first slot, `c(eᵢ)` moves onto `∇_{eᵢ} ψ`.
  have hfirst : ∑ i, ⟪cov ψ x (b i), c x (b i) (c x a (J x (ψ x)))⟫ =
      -⟪cov.diracOperator c ψ x, c x a (J x (ψ x))⟫ := by
    rw [diracOperator_eq_sum cov c ψ x b, sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hskew, neg_neg]
  -- In the terms with `ψ` in the first slot, the Clifford relation splits off `∇_a ψ`.
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ⟪ψ x, c x (b i) (c x a (J x (cov ψ x (b i))))⟫ =
        -⟪ψ x, c x a (c x (b i) (J x (cov ψ x (b i))))⟫ -
          2 * (⟪b i, a⟫ * ⟪ψ x, J x (cov ψ x (b i))⟫) := by
    rw [eq_sub_of_add_eq ((c x).apply_apply_add_swap_eq_neg_two_inner hcl (b i) a
      (J x (cov ψ x (b i)))), inner_sub_right, real_inner_smul_right]
    ring
  -- Skew-adjointness moves `c(a)` and `J` across the inner product onto the Dirac operator.
  have hadj (s t : V x) : ⟪s, c x a (J x t)⟫ = ⟪J x (c x a s), t⟫ := by
    rw [hJskew, hskew, neg_neg]
  have hsum : ∑ i, c x (b i) (J x (cov ψ x (b i))) = J x (cov.diracOperator c ψ x) := by
    simp only [diracOperator_eq_sum cov c ψ x b, map_sum, hJc]
  have hD : ∑ i, ⟪ψ x, c x a (c x (b i) (J x (cov ψ x (b i))))⟫ =
      ⟪cov.diracOperator c ψ x, c x a (J x (ψ x))⟫ := by
    rw [← inner_sum, ← map_sum, hsum, hadj, hJc, real_inner_comm]
  have hcurrent : ∑ i, ⟪b i, a⟫ * ⟪ψ x, J x (cov ψ x (b i))⟫ = ⟪ψ x, J x (cov ψ x a)⟫ := by
    conv_rhs => rw [← b.sum_repr' a]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
  -- Skew-adjointness of `J` writes the current as `⟪∇_a ψ, J ψ⟫`.
  have hJcur : ⟪ψ x, J x (cov ψ x a)⟫ = -⟪cov ψ x a, J x (ψ x)⟫ := by
    rw [← hJskew, real_inner_comm (ψ x)]
  rw [hfirst, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, hcurrent, hD, hJcur]
  ring

/-- *The divergence of the Clifford two-form at a solution of the Dirac equation* is the current
$`2 \langle \nabla_a \psi, J \psi \rangle`: under the hypotheses of
{name}`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm`, if $`D \psi = 0` at {lean}`x`,
then $`(\operatorname{div} \sigma_{\psi})(a) = 2 \langle \nabla_a \psi, J \psi \rangle`. -/
theorem divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero (a : TangentSpace I x)
    (hD : cov.diracOperator c ψ x = 0) :
    covT.divergenceBilinearTensor (cliffordTwoForm c J ψ) x a = 2 * ⟪cov ψ x a, J x (ψ x)⟫ := by
  rw [divergenceBilinearTensor_cliffordTwoForm covT hcov hcomp hψ hcd hJs hJpar hskew hcl hJskew
    hJc, hD, inner_zero_left]
  ring

/-- *The divergence of the Clifford two-form at a solution of the Dirac equation is first
order*: under the hypotheses of
{name}`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero`,
$`|(\operatorname{div} \sigma_{\psi})(a)| \le 2 \|J\| \|\nabla_a \psi\| \|\psi\|` at {lean}`x`. -/
theorem abs_divergenceBilinearTensor_cliffordTwoForm_le_of_diracOperator_eq_zero
    (a : TangentSpace I x) (hD : cov.diracOperator c ψ x = 0) :
    |covT.divergenceBilinearTensor (cliffordTwoForm c J ψ) x a| ≤
      2 * ‖J x‖ * ‖cov ψ x a‖ * ‖ψ x‖ := by
  rw [divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero covT hcov hcomp hψ hcd hJs
    hJpar hskew hcl hJskew hJc a hD, abs_mul, abs_two]
  calc 2 * |⟪cov ψ x a, J x (ψ x)⟫| ≤ 2 * (‖cov ψ x a‖ * (‖J x‖ * ‖ψ x‖)) := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((J x).le_opNorm _) (norm_nonneg _))
    _ = 2 * ‖J x‖ * ‖cov ψ x a‖ * ‖ψ x‖ := by ring

end CovariantDerivative
