/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Energy
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Weitzenbock
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weitzenböck formula and the split energy identity of a Dirac operator twisted by a one-form

Let $`V` be a Riemannian vector bundle over a Riemannian manifold $`M` without boundary, with a
metric connection $`\nabla` and a smooth Clifford multiplication $`c` by skew-adjoint endomorphisms,
satisfying the Clifford relation $`c(v) c(v) = -\|v\|^2` and compatible with $`\nabla` and the
Levi-Civita connection. Let $`J` be a smooth parallel field of skew-adjoint endomorphisms of $`V`
commuting with Clifford multiplication, such as multiplication by $`i` on a complex Clifford module,
and let $`\theta` be a smooth real one-form. This file applies the Weitzenböck formula
({name}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add`) and the energy
identity of a Dirac operator split along a parallel unit field
({name}`CovariantDerivative.IsMetricCompatible.integral_norm_diracOperator_sq_eq_sum_curvatureOperator`)
to the twisted connection $`\nabla' = \nabla + \theta \otimes J`
({name}`CovariantDerivative.smulRightOneForm`).

The twisted connection satisfies the hypotheses of these identities: it is smooth and metric
({name}`CovariantDerivative.contMDiffCovariantDerivative_addOneForm_smulRightOneForm`,
{name}`CovariantDerivative.IsMetricCompatible.addOneForm_smulRightOneForm`) and it stays compatible
with Clifford multiplication
({forward}`CovariantDerivative.addOneForm_smulRightOneForm_clifford_apply`). Its curvature is
$`R' = R + d\theta \otimes J`
({name}`CovariantDerivative.curvatureOperator_addOneForm_smulRightOneForm`), so its curvature tensor
is $`R'(u, v) \sigma = R(u, v) \sigma + d\theta(u, v) J \sigma`
({name}`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm`).

*The Weitzenböck formula.* For every orthonormal basis $`e_i` of $`T_x M`, the square of the Dirac
operator $`D'` of $`\nabla'` is

$`D'(D' \sigma) = \nabla'^*\nabla' \sigma + \frac{1}{2} \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma`
$`\quad + \frac{1}{2} \sum_i \sum_j d\theta(e_i, e_j) c(e_i) c(e_j) J \sigma`

at $`x` ({forward}`CovariantDerivative.diracOperator_diracOperator_addOneForm_smulRightOneForm_eq`):
the curvature of the reference connection $`\nabla` and the Clifford action of $`d\theta`, composed
with $`J`, enter separately. The Clifford relation, the differentiability of Clifford
multiplication, the commutation of $`J` with Clifford multiplication, the parallelism of $`J` along
$`\sigma`, the compatibility of $`\nabla` with $`c` and $`\nabla^T` and the vanishing of the torsion
of $`\nabla^T` are only needed at $`x`, while the smoothness of $`\nabla`, $`\sigma` and $`J` and
the metric compatibility of the connection $`\nabla^T` on the tangent bundle are global.
Specializing the corresponding statements for an arbitrary connection
({name}`CovariantDerivative.roughLaplacian_add_eq_zero_of_diracOperator_eq_zero`,
{name}`CovariantDerivative.IsMetricCompatible`.
{name (full := CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero)}`laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero`),
a section with $`D' \sigma = 0` near $`x` solves the second-order equation obtained by setting the
right-hand side to zero ({name}`CovariantDerivative`.
{forward (full := CovariantDerivative.roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero)}`roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero`),
and for a metric $`\nabla` and a skew-adjoint $`J` its squared norm satisfies the Bochner identity

$`\Delta |\sigma|^2 / 2 = \sum_i |\nabla'_{e_i} \sigma|^2 + \left\langle \frac{1}{2} \sum_i \sum_j c(e_i) c(e_j) (R(e_i, e_j) \sigma + d\theta(e_i, e_j) J \sigma), \sigma \right\rangle`

({name}`CovariantDerivative.IsMetricCompatible`.
{forward (full := CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_addOneForm_smulRightOneForm_eq_zero)}`laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_addOneForm_smulRightOneForm_eq_zero`),
the pointwise identity to which the maximum principle is applied. For the spinor bundle of a
$`\mathrm{Spin}^c` structure and the spin connection $`\nabla_{A_0}` of a reference connection
$`A_0` on the determinant line, the connection $`A_0 + 2 i b` gives $`\nabla_{A_0} + b \otimes i`,
and the twisting term is $`i c_2(db) \sigma`, with
$`c_2(db) = \sum_{i < j} db(e_i, e_j) c(e_i) c(e_j)`.

*The split energy identity.* For a parallel unit field $`T` and smooth fields $`e_1, \ldots, e_k`
completing it to an orthonormal frame and commuting with it, the curvature term of the energy
identity splits as

$`c(T) \sum_i c(e_i) R'(T, e_i) \sigma = c(T) \sum_i c(e_i) R(T, e_i) \sigma + c(T) c(a) J \sigma`,
$`a = \sum_i d\theta(T, e_i) e_i`

({forward}`CovariantDerivative.sum_clifford_curvatureOperator_addOneForm_smulRightOneForm`). The
vector $`a` is the metric dual of the contraction $`\iota_T d\theta`, since $`d\theta(T, T) = 0`.
When the curvature of $`\nabla` vanishes along $`T`, as on a Riemannian product $`S^1 \times Y` with
$`T = \partial_s`, only the twisting term remains, and for every compactly supported smooth section
$`\sigma`

$`\int \|D' \sigma\|^2 \, dV = \int \|\nabla'_T \sigma\|^2 \, dV + \int \|B'_T \sigma\|^2 \, dV + \int \langle \sigma, c(T) c(a) J \sigma \rangle \, dV`

({forward (full := CovariantDerivative.IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq)}`IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq`,
in the namespace {name}`CovariantDerivative`), where $`D'` and $`B'_T` are the Dirac and transverse
Dirac operators of $`\nabla'`.

For the spinor bundle of a $`\mathrm{Spin}^c` structure on $`S^1 \times Y`, changing the connection
on the determinant line by an imaginary one-form $`i b` changes the spin connection by the twist
with $`\theta = b / 2` and $`J` the multiplication by $`i`. The twisting term is then
$`(i / 2) c(T) c(\iota_T db) \sigma`, the mixed half-determinant curvature term of the square of the
product Dirac operator, whose pairing with a solution of the unperturbed Seiberg–Witten equations is
computed in
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Product.Energy")}`TauCeti.SeibergWitten.re_inner_I_div_two_smul_ι_mul_ι_twoVectorContraction`.

## Main results

* {forward}`CovariantDerivative.addOneForm_smulRightOneForm_clifford_apply`: the twisted connection
  is compatible with Clifford multiplication and a connection on the tangent bundle when $`\nabla`
  is and $`J` commutes with Clifford multiplication.
* {forward}`CovariantDerivative.diracOperator_diracOperator_addOneForm_smulRightOneForm_eq`,
  {forward}`CovariantDerivative.diracOperator_diracOperator_addOneForm_smulRightOneForm_eq_sum_lt`:
  the Weitzenböck formula of the twisted Dirac operator.
* {name}`CovariantDerivative`.
  {forward (full := CovariantDerivative.roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero)}`roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero`:
  the second-order equation satisfied by a solution of the twisted Dirac equation.
* {name}`CovariantDerivative.IsMetricCompatible`.
  {forward (full := CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_addOneForm_smulRightOneForm_eq_zero)}`laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_addOneForm_smulRightOneForm_eq_zero`,
  in the namespace {name}`CovariantDerivative`: the Bochner identity for such a solution.
* {forward}`CovariantDerivative.sum_clifford_curvatureOperator_addOneForm_smulRightOneForm`: the
  frame sum $`\sum_i c(e_i) R'(T, e_i) \sigma` of the twisted connection.
* {forward (full := CovariantDerivative.IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq_sum)}`IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq_sum`,
  in the namespace {name}`CovariantDerivative`: the energy identity of the twisted Dirac operator.
* {forward (full := CovariantDerivative.IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq)}`IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq`,
  in the namespace {name}`CovariantDerivative`: its form when the curvature of $`\nabla` vanishes
  along $`T`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D (the spinor bundles of a $`\mathrm{Spin}^c` structure and their connections).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem 15.
-/

public section

noncomputable section

open MeasureTheory Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {T : Π x : M, TangentSpace I x}
  {J : Π x : M, V x →L[ℝ] V x}

section Clifford

variable [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [VectorBundle ℝ F V] in
/-- *The twisted connection is compatible with Clifford multiplication.* If $`\nabla` satisfies
$`\nabla_u (c(Y) \tau) = c(\nabla^T_u Y) \tau + c(Y) \nabla_u \tau` at {lean}`x` for a connection
$`\nabla^T` on the tangent bundle, such as the Levi-Civita connection, and {lean}`J x` commutes with
Clifford multiplication, then so does $`\nabla + \theta \otimes J`. -/
theorem addOneForm_smulRightOneForm_clifford_apply (θ : SmoothForm I M ℝ 1)
    {cov : _root_.CovariantDerivative I F V}
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} {x : M}
    (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    {Y : Π y : M, TangentSpace I y} {τ : Π y : M, V y} {u : TangentSpace I x}
    (hcomp : cov (fun y ↦ c y (Y y) (τ y)) x u = c x (covT Y x u) (τ x) + c x (Y x) (cov τ x u)) :
    cov.addOneForm (smulRightOneForm θ J) (fun y ↦ c y (Y y) (τ y)) x u =
      c x (covT Y x u) (τ x) + c x (Y x) (cov.addOneForm (smulRightOneForm θ J) τ x u) := by
  simp only [addOneForm_smulRightOneForm_apply, hcomp, hJc, map_add, map_smul]
  abel

end Clifford

omit [FiniteDimensional ℝ E] in
/-- *The frame sum of the curvature of the twisted connection.* If {lean}`J` is parallel for
$`\nabla` along {lean}`σ` at {lean}`x`, then for vector fields {lean}`T` and $`e_1, \ldots, e_k`

$`\sum_i c(e_i) R^{\nabla + \theta \otimes J}(T, e_i) \sigma = \sum_i c(e_i) R^{\nabla}(T, e_i) \sigma + c\left(\sum_i d\theta(T, e_i) e_i\right) J \sigma`

at {lean}`x`. The other hypotheses are the differentiability at {lean}`x` of the vector fields and
of the sections $`\nabla_T \sigma`, $`\nabla_{e_i} \sigma` and $`J \sigma`. -/
theorem sum_clifford_curvatureOperator_addOneForm_smulRightOneForm [IsManifold I 1 M]
    (θ : SmoothForm I M ℝ 1) (cov : _root_.CovariantDerivative I F V) {ι : Type*} [Fintype ι]
    {e : ι → Π y : M, TangentSpace I y} {σ : Π y : M, V y} {x : M}
    (hT : MDiffAt (T% T) x) (he : ∀ i, MDiffAt (T% (e i)) x)
    (hTσ : MDiffAt (T% (fun y ↦ cov σ y (T y))) x)
    (heσ : ∀ i, MDiffAt (T% (fun y ↦ cov σ y (e i y))) x)
    (hJσ : MDiffAt (T% (fun y ↦ J y (σ y))) x)
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v)) :
    ∑ i, c x (e i x) (curvatureOperator (cov.addOneForm (smulRightOneForm θ J)) T (e i) σ x) =
      ∑ i, c x (e i x) (curvatureOperator cov T (e i) σ x) +
        c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)) := by
  simp only [curvatureOperator_addOneForm_smulRightOneForm cov θ J hT (he _) hTσ (heσ _) hJσ hJ,
    map_add, map_smul, Finset.sum_add_distrib, map_sum, sum_apply, smul_apply]

section Weitzenbock

variable [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) {x : M}
  (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
  (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v))
include hJs hσ hcl hcd hJc hJ

section Torsion

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
  (htor : covT.torsion x = 0)
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (covT v x w) (s x) + c x (v x) (cov s x w))
include hcovT htor hcomp

/-- *The Weitzenböck formula for a Dirac operator twisted by a scalar one-form.* Let $`\nabla` be a
smooth connection and {lean}`c` a Clifford multiplication satisfying
$`c(v)^2 = -\langle v, v \rangle` at {lean}`x`, differentiable there and compatible with $`\nabla`
and a metric connection $`\nabla^T` on the tangent bundle whose torsion vanishes at {lean}`x`. Let
{lean}`J` be a smooth field of endomorphisms commuting with Clifford multiplication at {lean}`x` and
parallel along the smooth section {lean}`σ` at {lean}`x`, and let {lean}`θ` be a smooth real
one-form. Then the Dirac operator $`D'` of the twisted connection
$`\nabla' = \nabla + \theta \otimes J` satisfies, for every orthonormal basis $`e_i` of $`T_x M`,

$`D'(D' \sigma) = \nabla'^*\nabla' \sigma + \frac{1}{2} \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \sigma`
$`\quad + \frac{1}{2} \sum_i \sum_j d\theta(e_i, e_j) c(e_i) c(e_j) J \sigma`

at {lean}`x`: the curvature term of the twist is the Clifford action of $`d\theta`, composed with
{lean}`J`. -/
theorem diracOperator_diracOperator_addOneForm_smulRightOneForm_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).diracOperator c
        ((cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ) x =
      (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian covT σ x +
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) +
          (2 : ℝ)⁻¹ • ∑ i, ∑ j,
            mextDeriv θ.val x ![b i, b j] • c x (b i) (c x (b j) (J x (σ x))) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  rw [diracOperator_diracOperator_eq_roughLaplacian_add _ c covT hcovT hσ hcd
    (fun hv hs w ↦ addOneForm_smulRightOneForm_clifford_apply θ hJc (hcomp hv hs w)) htor hcl b]
  simp only [curvatureTensor_addOneForm_smulRightOneForm cov θ hJs hσ hJ, map_add, map_smul,
    Finset.sum_add_distrib, smul_add, add_assoc]

/-- *The Weitzenböck formula for a Dirac operator twisted by a scalar one-form*, summed over
pairs. Under the hypotheses of
{name}`CovariantDerivative.diracOperator_diracOperator_addOneForm_smulRightOneForm_eq`, for every
orthonormal basis $`e_i` of $`T_x M` indexed by a linear order,

$`D'(D' \sigma) = \nabla'^*\nabla' \sigma + \sum_{i < j} c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \sigma + \sum_{i < j} d\theta(e_i, e_j) c(e_i) c(e_j) J \sigma`

at {lean}`x`. -/
theorem diracOperator_diracOperator_addOneForm_smulRightOneForm_eq_sum_lt {ι : Type*}
    [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).diracOperator c
        ((cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ) x =
      (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian covT σ x +
        ∑ i, ∑ j with i < j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) +
          ∑ i, ∑ j with i < j,
            mextDeriv θ.val x ![b i, b j] • c x (b i) (c x (b j) (J x (σ x))) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  rw [diracOperator_diracOperator_eq_roughLaplacian_add_sum_lt _ c covT hcovT hσ hcd
    (fun hv hs w ↦ addOneForm_smulRightOneForm_clifford_apply θ hJc (hcomp hv hs w)) htor hcl b]
  simp only [curvatureTensor_addOneForm_smulRightOneForm cov θ hJs hσ hJ, map_add, map_smul,
    Finset.sum_add_distrib, add_assoc]

/-- *The Weitzenböck equation of a solution of a twisted Dirac equation.* Under the hypotheses of
{name}`CovariantDerivative.diracOperator_diracOperator_addOneForm_smulRightOneForm_eq`, if the
twisted Dirac operator $`D' \sigma` vanishes near {lean}`x`, then at {lean}`x`

$`\nabla'^*\nabla' \sigma + \frac{1}{2} \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \sigma + \frac{1}{2} \sum_i \sum_j d\theta(e_i, e_j) c(e_i) c(e_j) J \sigma = 0`

for every orthonormal basis $`e_i` of $`T_x M`. This is the second-order equation for a solution of
the Dirac equation of a connection changed by a scalar one-form, in which the curvature of the
reference connection $`\nabla` enters as a term of order zero. -/
theorem roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hD : ∀ᶠ y in 𝓝 x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ y = 0) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian covT σ x +
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) +
          (2 : ℝ)⁻¹ • ∑ i, ∑ j,
            mextDeriv θ.val x ![b i, b j] • c x (b i) (c x (b j) (J x (σ x))) = 0 := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have h := roughLaplacian_add_eq_zero_of_diracOperator_eq_zero _ c covT hcovT hσ hcd
    (fun hv hs w ↦ addOneForm_smulRightOneForm_clifford_apply θ hJc (hcomp hv hs w)) htor hcl b hD
  simpa only [curvatureTensor_addOneForm_smulRightOneForm cov θ hJs hσ hJ, map_add, map_smul,
    Finset.sum_add_distrib, smul_add, add_assoc] using h

end Torsion

namespace IsMetricCompatible

/-- *The Bochner identity for a solution of a twisted Dirac equation.* Let $`\nabla` be a smooth
metric connection and {lean}`c` a Clifford multiplication satisfying
$`c(v)^2 = -\langle v, v \rangle` at {lean}`x`, differentiable there and compatible with $`\nabla`
and the Levi-Civita connection. Let {lean}`J` be a smooth field of skew-adjoint endomorphisms
commuting with Clifford multiplication at {lean}`x` and parallel along the smooth section {lean}`σ`
at {lean}`x`, and let {lean}`θ` be a smooth real one-form. If the Dirac operator $`D'` of
$`\nabla' = \nabla + \theta \otimes J` annihilates {lean}`σ` near {lean}`x`, then for every
orthonormal basis $`e_i` of $`T_x M`

$`\Delta |\sigma|^2 / 2 = \sum_i |\nabla'_{e_i} \sigma|^2 + \langle \frac{1}{2} \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \sigma`
$`\quad + \frac{1}{2} \sum_i \sum_j d\theta(e_i, e_j) c(e_i) c(e_j) J \sigma, \sigma \rangle`

at {lean}`x`, where $`\Delta = \operatorname{div} \circ \operatorname{grad}` is the Laplace–Beltrami
operator. This is the pointwise identity to which the maximum principle is applied to bound
$`|\sigma|`. -/
theorem laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_addOneForm_smulRightOneForm_eq_zero
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ F V] (hcov : cov.IsMetricCompatible)
    (hJskew : ∀ y (s t : V y), ⟪J y s, t⟫ = -⟪s, J y t⟫)
    (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hD : ∀ᶠ y in 𝓝 x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ y = 0) :
    laplaceBeltrami I (fun y ↦ ‖σ y‖ ^ 2) x / 2 =
      ∑ i, ‖cov.addOneForm (smulRightOneForm θ J) σ x (b i)‖ ^ 2 +
        ⟪(2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) +
          (2 : ℝ)⁻¹ • ∑ i, ∑ j,
            mextDeriv θ.val x ![b i, b j] • c x (b i) (c x (b j) (J x (σ x))), σ x⟫ := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  rw [laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero
    (hcov.addOneForm_smulRightOneForm θ hJskew) c hσ hcd
    (fun hv hs w ↦ addOneForm_smulRightOneForm_clifford_apply θ hJc (hcomp hv hs w)) hcl b hD]
  simp only [curvatureTensor_addOneForm_smulRightOneForm cov θ hJs hσ hJ, map_add, map_smul,
    Finset.sum_add_distrib, smul_add]

end IsMetricCompatible

end Weitzenbock

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

namespace IsMetricCompatible

/-- *The energy identity of a Dirac operator twisted by a scalar one-form.* Let $`\nabla` be a
smooth metric connection compatible with a smooth Clifford multiplication {lean}`c` by skew-adjoint
endomorphisms satisfying the Clifford relation $`c(v) c(v) = -\langle v, v \rangle`, and with the
Levi-Civita connection. Let {lean}`J` be a smooth field of skew-adjoint endomorphisms commuting with
Clifford multiplication and parallel for $`\nabla`, let {lean}`θ` be a smooth real one-form, and let
{lean}`T` be a parallel unit vector field completed to an orthonormal frame by smooth fields
$`e_1, \ldots, e_k` commuting with {lean}`T`. Then the Dirac operator $`D'` and the transverse Dirac
operator $`B'_T` of $`\nabla' = \nabla + \theta \otimes J` satisfy, for every compactly supported
smooth section {lean}`σ`,

$`\int \|D' \sigma\|^2 \, dV = \int \|\nabla'_T \sigma\|^2 \, dV + \int \|B'_T \sigma\|^2 \, dV`
$`\quad + \int \left\langle \sigma, c(T) \left(\sum_i c(e_i) R^{\nabla}(T, e_i) \sigma + c\left(\sum_i d\theta(T, e_i) e_i\right) J \sigma\right) \right\rangle \, dV`

for the Riemannian volume. -/
theorem integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq_sum (θ : SmoothForm I M ℝ 1)
    (hc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) x (c x)))
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcomp : ∀ (Y : Π y : M, TangentSpace I y) (τ : Π y : M, V y), CMDiff ∞ (T% Y) →
      CMDiff ∞ (T% τ) → ∀ x u, cov (fun y ↦ c y (Y y) (τ y)) x u =
        c x (leviCivitaConnection I M Y x u) (τ x) + c x (Y x) (cov τ x u))
    (hcov : cov.IsMetricCompatible)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJpar : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) →
      ∀ x v, cov (fun y ↦ J y (τ y)) x v = J x (cov τ x v))
    (hTs : CMDiff ∞ (T% T)) (hTpar : ∀ x, leviCivitaConnection I M T x = 0)
    (hT1 : ∀ x, ‖T x‖ = 1) {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y)
    (he : ∀ i, CMDiff ∞ (T% (e i)))
    (hframe : ∀ x, ∃ b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x),
      b none = T x ∧ ∀ i, b (some i) = e i x)
    (hbr : ∀ i x, VectorField.mlieBracket I T (e i) x = 0)
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hσc : IsCompact (closure {x | σ x ≠ 0})) :
    ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x‖ ^ 2
        ∂riemannianVolume I M =
      ∫ x, ‖cov.addOneForm (smulRightOneForm θ J) σ x (T x)‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).transverseDiracOperator c T σ x‖ ^ 2
          ∂riemannianVolume I M +
          ∫ x, ⟪σ x, c x (T x) (∑ i, c x (e i x) (curvatureOperator cov T (e i) σ x) +
            c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)))⟫
              ∂riemannianVolume I M := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  rw [integral_norm_diracOperator_sq_eq_sum_curvatureOperator hc hskew
    (fun Y τ hY hτ x u ↦ addOneForm_smulRightOneForm_clifford_apply θ (hJc x) (hcomp Y τ hY hτ x u))
    (hcov.addOneForm_smulRightOneForm θ hJskew) hcl hTs hTpar hT1 e he hframe hbr hσ hσc]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hσ' : CMDiff (∞ + 1) (T% σ) := by simpa using hσ
  dsimp only
  rw [sum_clifford_curvatureOperator_addOneForm_smulRightOneForm θ cov
    (hTs.mdifferentiableAt (by simp)) (fun i ↦ (he i).mdifferentiableAt (by simp))
    ((cov.contMDiff_apply hTs hσ').mdifferentiableAt (by simp))
    (fun i ↦ (cov.contMDiff_apply (he i) hσ').mdifferentiableAt (by simp))
    ((hJs.clm_bundle_apply hσ).mdifferentiableAt (by simp)) (hJpar σ hσ x)]

/-- *The energy identity of a Dirac operator twisted by a scalar one-form, on a product.* Under the
hypotheses of
{name}`IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq_sum`, if the
curvature $`R^{\nabla}(T, e_i) \sigma` of $`\nabla` vanishes, as on a Riemannian product
$`S^1 \times Y` with $`T = \partial_s`, then

$`\int \|D' \sigma\|^2 \, dV = \int \|\nabla'_T \sigma\|^2 \, dV + \int \|B'_T \sigma\|^2 \, dV + \int \left\langle \sigma, c(T) c\left(\sum_i d\theta(T, e_i) e_i\right) J \sigma \right\rangle \, dV`

for the Dirac operator $`D'` and the transverse Dirac operator $`B'_T` of
$`\nabla' = \nabla + \theta \otimes J`. -/
theorem integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq (θ : SmoothForm I M ℝ 1)
    (hc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) x (c x)))
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcomp : ∀ (Y : Π y : M, TangentSpace I y) (τ : Π y : M, V y), CMDiff ∞ (T% Y) →
      CMDiff ∞ (T% τ) → ∀ x u, cov (fun y ↦ c y (Y y) (τ y)) x u =
        c x (leviCivitaConnection I M Y x u) (τ x) + c x (Y x) (cov τ x u))
    (hcov : cov.IsMetricCompatible)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJpar : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) →
      ∀ x v, cov (fun y ↦ J y (τ y)) x v = J x (cov τ x v))
    (hTs : CMDiff ∞ (T% T)) (hTpar : ∀ x, leviCivitaConnection I M T x = 0)
    (hT1 : ∀ x, ‖T x‖ = 1) {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y)
    (he : ∀ i, CMDiff ∞ (T% (e i)))
    (hframe : ∀ x, ∃ b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x),
      b none = T x ∧ ∀ i, b (some i) = e i x)
    (hbr : ∀ i x, VectorField.mlieBracket I T (e i) x = 0)
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hσc : IsCompact (closure {x | σ x ≠ 0}))
    (hR : ∀ i x, curvatureOperator cov T (e i) σ x = 0) :
    ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x‖ ^ 2
        ∂riemannianVolume I M =
      ∫ x, ‖cov.addOneForm (smulRightOneForm θ J) σ x (T x)‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).transverseDiracOperator c T σ x‖ ^ 2
          ∂riemannianVolume I M +
          ∫ x, ⟪σ x, c x (T x) (c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x)
            (J x (σ x)))⟫ ∂riemannianVolume I M := by
  rw [integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq_sum θ hc hskew hcomp hcov hcl
    hJs hJskew hJc hJpar hTs hTpar hT1 e he hframe hbr hσ hσc]
  simp only [hR, map_zero, Finset.sum_const_zero, zero_add]

end IsMetricCompatible

end CovariantDerivative
