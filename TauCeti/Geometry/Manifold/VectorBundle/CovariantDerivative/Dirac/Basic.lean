/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirac operator of a connection and a Clifford multiplication

Let $`V` be a vector bundle over a Riemannian manifold $`M`, with a connection $`\nabla` and a
_Clifford multiplication_ $`c`, a family of linear maps
$`c(x) : T_x M \to \operatorname{End}(V(x))`. The *Dirac operator* of $`(\nabla, c)` sends a section
$`\sigma` to the metric contraction of the bilinear map $`(u, w) \mapsto c(u) (\nabla_w \sigma)`,

$`D \sigma = \sum_i c(e_i) \nabla_{e_i} \sigma`,

for any orthonormal basis $`e_i` of the tangent space
({forward}`CovariantDerivative.diracOperator_eq_sum`), or
$`\sum_i c_0(e_i) \kappa (\nabla_{\tau^{-1} e_i} \sigma)` when read through a frame
$`(\tau, \kappa)` carrying $`c` to a model multiplication $`c_0`
({forward}`CovariantDerivative.map_diracOperator_eq_sum`). The contraction is the metric trace
{name}`LinearMap.BilinMap.metricTrace`, against the canonical covariant tensor
{name}`InnerProductSpace.canonicalCovariantTensor`, so the definition involves no choice of frame.
As a function of $`\nabla\sigma` at $`x` it is the linear contraction
{name}`LinearMap.metricTraceCompl₂` of $`c(x)` ({forward}`CovariantDerivative.diracOperator_def`),
so its algebraic laws are those of that linear map.

The definition and the first-order calculus below allow the multiplication to land in a second
bundle $`V'`, $`c(x) : T_x M \to \operatorname{Hom}(V(x), V'(x))`. This covers the chiral pieces
$`D^+ : V^+ \to V^-` and $`D^- : V^- \to V^+` of the Dirac operator of a graded Clifford module, on
which Clifford multiplication exchanges the summands
({module -checked}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Prod`).

When $`V` is a Hermitian Clifford module, so that $`c(v)^2 = -\|v\|^2` and each $`c(v)` is
skew-adjoint, and $`\nabla` is compatible with $`c` and the Levi-Civita connection, this is the
Dirac operator of the Clifford module. For the spinor bundle of a $`\operatorname{Spin}^c` structure
on a four-manifold and the spin connection $`\nabla_A` of a unitary connection $`A` on its
determinant line, its restriction to the positive spinors is the Dirac operator $`D_A` of the
Seiberg–Witten equations. None of these hypotheses is used by the first-order calculus of this file:

* $`D` is additive on differentiable sections and commutes with constants
  ({forward (full := CovariantDerivative.diracOperator_add)}`diracOperator_add`,
  {forward (full := CovariantDerivative.diracOperator_const_smul)}`diracOperator_const_smul`).
* *Locality.* $`D \sigma x` depends only on $`\nabla\sigma` at $`x`
  ({forward (full := CovariantDerivative.diracOperator_congr)}`diracOperator_congr`), hence, for
  sections differentiable at the point, only on the germ of $`\sigma` at $`x`
  ({forward (full := CovariantDerivative.diracOperator_congr_of_eventuallyEq)}`diracOperator_congr_of_eventuallyEq`).
* *Leibniz rule.* For a differentiable function $`f`,
  $`D (f \sigma) = f D \sigma + c(\operatorname{grad}(f)) \sigma`
  ({forward (full := CovariantDerivative.diracOperator_smul)}`diracOperator_smul`). So the
  commutator of $`D` with multiplication by $`f` is the operator of order zero
  $`c(\operatorname{grad}(f))`
  ({forward (full := CovariantDerivative.diracOperator_smul_sub)}`diracOperator_smul_sub`): the
  principal symbol of $`D` at a covector $`\xi` is Clifford multiplication by its metric dual
  $`\xi^\sharp`, in the geometric convention. Every double commutator $`[[D, f], g]` vanishes, so
  $`D` has order one
  ({forward (full := CovariantDerivative.diracOperator_smul_smul_sub)}`diracOperator_smul_smul_sub`).
* *Ellipticity.* Under the Clifford relation $`c(v) c(v) = -\langle v, v \rangle`, the symbol
  $`c(\operatorname{grad}(f))` is injective where $`df \ne 0`: if $`[D, f] \sigma` vanishes at such
  a point, so does $`\sigma`
  ({forward (full := CovariantDerivative.eq_zero_of_diracOperator_smul_sub_eq_zero)}`eq_zero_of_diracOperator_smul_sub_eq_zero`).
* *Gradings.* If an endomorphism $`\gamma` anticommutes with Clifford multiplication and
  $`\nabla\sigma` lies in its $`a`-eigenspace at a point, then $`D \sigma` lies in its
  $`-a`-eigenspace there
  ({forward (full := CovariantDerivative.apply_diracOperator_eq_neg_smul)}`apply_diracOperator_eq_neg_smul`).
* *Naturality.* If $`\nabla' \tau = g \circ \nabla \sigma` at $`x` for maps $`g`, $`g'` intertwining
  Clifford multiplication, $`g' c(v) = c(v) g`, then $`D' \tau = g' (D \sigma)`
  ({forward (full := CovariantDerivative.diracOperator_eq_apply_of_eq_comp)}`diracOperator_eq_apply_of_eq_comp`);
  this is the gauge covariance of $`D`. More generally, a fibrewise linear map $`L : V \to W` that
  intertwines the Clifford multiplications and the connections intertwines the Dirac operators,
  $`D_W (L \sigma) = L (D_V \sigma)`
  ({forward (full := CovariantDerivative.diracOperator_linearMap_apply)}`diracOperator_linearMap_apply`).
  If $`L` anticommutes with the Clifford multiplications instead, then
  $`D_W (L \sigma) = -L (D_V \sigma)`
  ({forward (full := CovariantDerivative.diracOperator_linearMap_apply_eq_neg)}`diracOperator_linearMap_apply_eq_neg`);
  for a parallel grading $`\gamma` anticommuting with $`c`, such as the chirality of an
  even-dimensional Clifford module, this gives $`D \gamma = -\gamma D`.
* *Change of connection.* Adding to $`\nabla` a one-form $`A` with values in the endomorphisms of
  $`V` adds the term of order zero $`\sum_i c(e_i) A(e_i)`, the metric trace of
  $`(u, w) \mapsto c(u) A(w)`, to $`D`
  ({forward (full := CovariantDerivative.diracOperator_addOneForm)}`diracOperator_addOneForm`). When
  $`A(w) \sigma = \theta(w) v` at $`x` for a real one-form $`\theta` and a vector $`v` of the fibre,
  this term is $`c(\theta^\sharp) v`
  ({forward (full := CovariantDerivative.diracOperator_addOneForm_of_forall_apply_eq)}`diracOperator_addOneForm_of_forall_apply_eq`).
  For the spin connection of $`A + a`, with $`a` an imaginary one-form on the determinant line,
  $`\nabla_{A + a} = \nabla_A + a / 2`, so this is the law $`D_{A + a} = D_A + c(a) / 2`. More
  generally, if $`A_x(\sigma_x) = \langle u, \cdot \rangle v`, the change is $`c(u) v`
  ({forward (full := CovariantDerivative.diracOperator_addOneForm_of_apply_eq_inner_smul)}`diracOperator_addOneForm_of_apply_eq_inner_smul`),
  and this holds for any second connection with
  $`\nabla'_w \sigma = \nabla_w \sigma + \langle u, w \rangle v` at $`x`
  ({forward (full := CovariantDerivative.diracOperator_eq_add_of_forall_apply_eq)}`diracOperator_eq_add_of_forall_apply_eq`).

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 (Dirac operators of Clifford bundles).
* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_, 3rd ed., World Scientific,
  Definition 12.1.64 and Proposition 12.1.65.
* N. Berline, E. Getzler, M. Vergne, _Heat Kernels and Dirac Operators_, Springer, 1992,
  Section 3.3.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]
  {V' : M → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
  [∀ x, ContinuousSMul ℝ (V' x)]
  (cov : _root_.CovariantDerivative I F V)
  {σ τ : Π y : M, V y}

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Hom

variable (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V' x)

/-- The *Dirac operator* $`D \sigma = \sum_i c(e_i) \nabla_{e_i} \sigma` of a connection $`\nabla`
and a Clifford multiplication {lean}`c` at {lean}`x`: the metric contraction
{name}`LinearMap.metricTraceCompl₂` of {lean}`c x` against $`\nabla\sigma x`
({forward}`diracOperator_def`), that is the metric trace of the bilinear map
$`(u, w) \mapsto c(u) (\nabla_w \sigma)` on the tangent space. In an orthonormal basis it is the sum
$`\sum_i c(e_i) \nabla_{e_i} \sigma` ({forward}`diracOperator_eq_sum`). -/
def diracOperator (σ : Π y : M, V y) (x : M) : V' x :=
  (ContinuousLinearMap.toLinearMap₁₂ (c x)).metricTraceCompl₂ (cov σ x).toLinearMap

/-- The Dirac operator at {lean}`x` is the metric contraction of {lean}`c x` against
$`\nabla\sigma x`, a linear map in $`\nabla\sigma x`. -/
theorem diracOperator_def (σ : Π y : M, V y) (x : M) :
    cov.diracOperator c σ x =
      (ContinuousLinearMap.toLinearMap₁₂ (c x)).metricTraceCompl₂ (cov σ x).toLinearMap := by
  rw [diracOperator]

/-- *The Dirac operator in an orthonormal frame.* For every orthonormal basis $`e_i` of the tangent
space at {lean}`x`, $`D \sigma = \sum_i c(e_i) \nabla_{e_i} \sigma`. In particular the sum does not
depend on the basis. -/
theorem diracOperator_eq_sum (σ : Π y : M, V y) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.diracOperator c σ x = ∑ i, c x (b i) (cov σ x (b i)) := by
  rw [diracOperator_def, LinearMap.metricTraceCompl₂_apply,
    LinearMap.BilinMap.metricTrace_eq_sum _ b]
  simp only [LinearMap.compl₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.coe_coe]

/-- The Dirac operator of a section whose covariant derivative vanishes at {lean}`x` vanishes at
{lean}`x`. In particular $`D 0 = 0`. -/
theorem diracOperator_eq_zero_of_eq_zero (x : M) (hσ : cov σ x = 0) :
    cov.diracOperator c σ x = 0 := by
  rw [diracOperator_def, hσ, ContinuousLinearMap.toLinearMap_zero, map_zero]

/-- The Dirac operator of the zero section is zero. -/
@[simp]
theorem diracOperator_zero [VectorBundle ℝ F V] (x : M) :
    cov.diracOperator c (0 : Π y : M, V y) x = 0 :=
  cov.diracOperator_eq_zero_of_eq_zero c x (by simp)

/-- The Dirac operator at {lean}`x` depends on {lean}`σ` only through its covariant derivative
$`\nabla\sigma` at {lean}`x`. -/
theorem diracOperator_congr {x : M} (h : cov σ x = cov τ x) :
    cov.diracOperator c σ x = cov.diracOperator c τ x := by
  rw [diracOperator_def, diracOperator_def, h]

/-- *Locality.* For sections differentiable at {lean}`x`, the Dirac operator at {lean}`x` depends
only on their germ at {lean}`x`. -/
theorem diracOperator_congr_of_eventuallyEq {x : M} (hσ : MDiffAt (T% σ) x)
    (hτ : MDiffAt (T% τ) x) (h : ∀ᶠ y in 𝓝 x, σ y = τ y) :
    cov.diracOperator c σ x = cov.diracOperator c τ x :=
  cov.diracOperator_congr c <|
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hτ univ_mem h

/-- The Dirac operator is additive on sections differentiable at the point. -/
theorem diracOperator_add {x : M} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    cov.diracOperator c (σ + τ) x = cov.diracOperator c σ x + cov.diracOperator c τ x := by
  rw [diracOperator_def, diracOperator_def,
    diracOperator_def, cov.isCovariantDerivativeOnUniv.add hσ hτ,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- The Dirac operator commutes with multiplication of a differentiable section by a
constant. -/
theorem diracOperator_const_smul {x : M} (a : ℝ) (hσ : MDiffAt (T% σ) x) :
    cov.diracOperator c (a • σ) x = a • cov.diracOperator c σ x := by
  rw [diracOperator_def, diracOperator_def,
    cov.isCovariantDerivativeOnUniv.smul_const a hσ, ContinuousLinearMap.toLinearMap_smul, map_smul]

/-- The Dirac operator commutes with negation of a differentiable section. -/
theorem diracOperator_neg {x : M} (hσ : MDiffAt (T% σ) x) :
    cov.diracOperator c (-σ) x = -cov.diracOperator c σ x := by
  rw [← neg_one_smul ℝ σ, cov.diracOperator_const_smul c (-1) hσ, neg_one_smul]

/-- The Dirac operator commutes with differences of differentiable sections. -/
theorem diracOperator_sub [VectorBundle ℝ F V] {x : M} (hσ : MDiffAt (T% σ) x)
    (hτ : MDiffAt (T% τ) x) :
    cov.diracOperator c (σ - τ) x = cov.diracOperator c σ x - cov.diracOperator c τ x := by
  rw [sub_eq_add_neg, cov.diracOperator_add c hσ (mdifferentiableAt_neg_section hτ),
    cov.diracOperator_neg c hτ, sub_eq_add_neg]

/-! ### The Leibniz rule and the principal symbol -/

section Leibniz

variable [IsManifold I 1 M] {f g : M → ℝ}

/-- *The Leibniz rule for the Dirac operator.* For a function {lean}`f` and a section {lean}`σ`,
both differentiable at {lean}`x`, $`D (f \sigma) = f D \sigma + c(\operatorname{grad}(f)) \sigma`.
Thus the commutator of $`D` with multiplication by {lean}`f` is Clifford multiplication by the
gradient of {lean}`f`. -/
theorem diracOperator_smul {x : M} (hf : MDiffAt f x) (hσ : MDiffAt (T% σ) x) :
    cov.diracOperator c (f • σ) x =
      f x • cov.diracOperator c σ x + c x (TauCeti.Manifold.mgradient I f x) (σ x) := by
  -- The Leibniz correction contracts `c x` against the rank-one map `w ↦ ⟪grad f, w⟫ • σ x`.
  rw [diracOperator_def, diracOperator_def,
    cov.isCovariantDerivativeOnUniv.leibniz hσ hf, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_smulRight,
    TauCeti.Manifold.toLinearMap_mvfderiv_eq_innerₗ_mgradient, map_add, map_smul,
    LinearMap.metricTraceCompl₂_apply _
      ((innerₗ _ (TauCeti.Manifold.mgradient I f x)).smulRight (σ x)),
    LinearMap.BilinMap.metricTrace_compl₂_innerₗ_smulRight,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- *The principal symbol of the Dirac operator.* The commutator of $`D` with multiplication by a
function {lean}`f` is Clifford multiplication by its gradient:
$`D (f \sigma) - f D \sigma = c(\operatorname{grad}(f)) \sigma`. -/
theorem diracOperator_smul_sub {x : M} (hf : MDiffAt f x) (hσ : MDiffAt (T% σ) x) :
    cov.diracOperator c (f • σ) x - f x • cov.diracOperator c σ x =
      c x (TauCeti.Manifold.mgradient I f x) (σ x) := by
  rw [diracOperator_smul cov c hf hσ, add_sub_cancel_left]

/-- *The Dirac operator has order one.* Every double commutator of $`D` with multiplications by
functions vanishes: $`D (f g \sigma) - f D (g \sigma) - g D (f \sigma) + f g D \sigma = 0`. -/
theorem diracOperator_smul_smul_sub [VectorBundle ℝ F V] {x : M} (hf : MDiffAt f x)
    (hg : MDiffAt g x) (hσ : MDiffAt (T% σ) x) :
    cov.diracOperator c (f • g • σ) x - f x • cov.diracOperator c (g • σ) x -
        g x • cov.diracOperator c (f • σ) x + (f x * g x) • cov.diracOperator c σ x = 0 := by
  rw [diracOperator_smul cov c hf (hg.smul_section hσ), diracOperator_smul cov c hg hσ,
    diracOperator_smul cov c hf hσ, Pi.smul_apply', map_smul]
  module

/-- *Ellipticity of the Dirac operator.* If the Clifford multiplication satisfies the Clifford
relation $`c'(v) c(v) = -\langle v, v \rangle` at {lean}`x` for some multiplication {lean}`c'` back
from {lean}`V'` to {lean}`V`, such as $`c' = c` when $`V' = V`, and $`df \ne 0` at {lean}`x`, then
the commutator $`[D, f] \sigma` vanishes at {lean}`x` only if {lean}`σ` does: the principal symbol
$`c(\operatorname{grad}(f))` is injective. -/
theorem eq_zero_of_diracOperator_smul_sub_eq_zero {x : M}
    {c' : TangentSpace I x →L[ℝ] V' x →L[ℝ] V x}
    (hc : ∀ (v : TangentSpace I x) (s : V x), c' v (c x v s) = -⟪v, v⟫ • s)
    (hf : MDiffAt f x) (hσ : MDiffAt (T% σ) x) (hdf : TauCeti.Manifold.mgradient I f x ≠ 0)
    (h : cov.diracOperator c (f • σ) x - f x • cov.diracOperator c σ x = 0) :
    σ x = 0 := by
  rw [diracOperator_smul_sub cov c hf hσ] at h
  have h2 := hc (TauCeti.Manifold.mgradient I f x) (σ x)
  rw [h, map_zero, eq_comm, neg_smul, neg_eq_zero] at h2
  exact (smul_eq_zero.1 h2).resolve_left (inner_self_ne_zero.2 hdf)

end Leibniz

/-! ### Change of connection -/

/-- *Change of connection.* Adding to $`\nabla` a one-form {lean}`A` with values in the
endomorphisms of {lean}`V` adds to the Dirac operator the metric trace of the pairing
$`(u, w) \mapsto c(u) (A(w) \sigma)`, that is $`\sum_i c(e_i) A(e_i) \sigma` in any orthonormal
basis $`e_i` of the tangent space at {lean}`x` ({name}`LinearMap.BilinMap.metricTrace_eq_sum`). -/
theorem diracOperator_addOneForm (A : Π y : M, V y →L[ℝ] TangentSpace I y →L[ℝ] V y)
    (σ : Π y : M, V y) (x : M) :
    (cov.addOneForm A).diracOperator c σ x =
      cov.diracOperator c σ x + LinearMap.BilinMap.metricTrace
        ((ContinuousLinearMap.toLinearMap₁₂ (c x)).compl₂ (A x (σ x)).toLinearMap) := by
  rw [diracOperator_def, diracOperator_def,
    addOneForm_apply, ContinuousLinearMap.toLinearMap_add, map_add,
    LinearMap.metricTraceCompl₂_apply _ (A x (σ x)).toLinearMap]

/-- *Change of connection at a point.* If a second connection $`\nabla'` differentiates {lean}`σ` at
{lean}`x` as $`\nabla'_w \sigma = \nabla_w \sigma + \langle u, w \rangle v` for every tangent vector
$`w`, then its Dirac operator at {lean}`x` is $`D' \sigma = D \sigma + c(u) v`. The two connections
need not differ by a global one-form. -/
theorem diracOperator_eq_add_of_forall_apply_eq (cov' : _root_.CovariantDerivative I F V)
    {x : M} {u : TangentSpace I x} {v : V x} (h : ∀ w, cov' σ x w = cov σ x w + ⟪u, w⟫ • v) :
    cov'.diracOperator c σ x = cov.diracOperator c σ x + c x u v := by
  -- The difference contracts `c x` against the rank-one map `w ↦ ⟪u, w⟫ • v`.
  have h' : (cov' σ x).toLinearMap =
      (cov σ x).toLinearMap + (innerₗ (TangentSpace I x) u).smulRight v :=
    LinearMap.ext fun w ↦ by
      rw [ContinuousLinearMap.coe_coe, h, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
        LinearMap.smulRight_apply, innerₗ_apply_apply]
  rw [diracOperator_def, diracOperator_def, h', map_add,
    LinearMap.metricTraceCompl₂_apply _ ((innerₗ (TangentSpace I x) u).smulRight v),
    LinearMap.BilinMap.metricTrace_compl₂_innerₗ_smulRight,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- *Change of connection by an inner-product one-form.* If the one-form {lean}`A` acts on {lean}`σ`
at {lean}`x` by $`A_x(\sigma_x)(w) = \langle u, w \rangle v`, then adding it to $`\nabla` adds
$`c(u) v` to the Dirac operator at {lean}`x`. For $`v = \sigma_x` this is the change
$`D_{\nabla + u^\flat} = D_\nabla + c(u)` under the addition of a real one-form; for the spinors of
a $`\operatorname{Spin}^c` structure and an imaginary one-form $`i a` added to the determinant
connection, $`v = (i / 2) \sigma_x`. -/
theorem diracOperator_addOneForm_of_apply_eq_inner_smul
    (A : Π y : M, V y →L[ℝ] TangentSpace I y →L[ℝ] V y) {x : M} {u : TangentSpace I x}
    {v : V x} (hA : ∀ w, A x (σ x) w = ⟪u, w⟫ • v) :
    (cov.addOneForm A).diracOperator c σ x = cov.diracOperator c σ x + c x u v :=
  cov.diracOperator_eq_add_of_forall_apply_eq c (cov.addOneForm A) fun w ↦ by
    rw [addOneForm_apply]
    exact congrArg (cov σ x w + ·) (hA w)

/-- *Change of connection by a scalar one-form.* If the endomorphism-valued one-form {lean}`A` acts
on {lean}`σ` at {lean}`x` as $`A(w)(\sigma_x) = \theta(w) v`, for a real covector {lean}`θ` and a
vector {lean}`v` of the fibre, then adding {lean}`A` to $`\nabla` adds $`c(\theta^\sharp) v` to the
Dirac operator at {lean}`x`, where $`\theta^\sharp` is the metric dual of {lean}`θ`. For the spin
connection of a unitary connection on the determinant line, changing the connection by an imaginary
one-form $`a = i \theta` changes the spin connection by $`a / 2`, that is $`v = (i / 2) \sigma_x`,
and this is the law $`D_{A + a} = D_A + c(a) / 2`. -/
theorem diracOperator_addOneForm_of_forall_apply_eq [IsManifold I 1 M]
    (A : Π y : M, V y →L[ℝ] TangentSpace I y →L[ℝ] V y) (σ : Π y : M, V y) {x : M}
    (θ : TangentSpace I x →L[ℝ] ℝ) (v : V x) (hA : ∀ w, A x (σ x) w = θ w • v) :
    (cov.addOneForm A).diracOperator c σ x =
      cov.diracOperator c σ x + c x (Riemannian.Tensor.rieszDual x θ) v :=
  cov.diracOperator_addOneForm_of_apply_eq_inner_smul c A fun w ↦ by
    rw [hA, Riemannian.Tensor.inner_rieszDual]

/-- *Naturality of the Dirac operator.* Let {lean}`g` and {lean}`g'` be linear maps of the fibres at
{lean}`x` of {lean}`V` and of {lean}`V'` which intertwine Clifford multiplication,
$`g' c(v) = c(v) g`. If a second connection $`\nabla'` differentiates {lean}`τ` at {lean}`x` as
{lean}`g` applied to the covariant derivative of {lean}`σ`, $`\nabla' \tau = g \circ \nabla \sigma`,
then $`D' \tau = g' (D \sigma)` at {lean}`x`. For a gauge transformation $`u` commuting with
{lean}`c`, with $`g = g' = u`, and the transformed connection
$`\nabla^u = u \circ \nabla \circ u^{-1}`, applied to $`\tau = u \sigma`, this is the gauge
covariance $`D_{\nabla^u} (u \sigma) = u (D_\nabla \sigma)`. -/
theorem diracOperator_eq_apply_of_eq_comp (cov' : _root_.CovariantDerivative I F V) {x : M}
    (g : V x →L[ℝ] V x) (g' : V' x →L[ℝ] V' x) (hg : ∀ v, g' ∘L c x v = c x v ∘L g)
    (h : cov' τ x = g ∘L cov σ x) :
    cov'.diracOperator c τ x = g' (cov.diracOperator c σ x) := by
  rw [diracOperator_def, diracOperator_def, h,
    ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.metricTraceCompl₂_comp (ContinuousLinearMap.toLinearMap₁₂ (c x))
    (ContinuousLinearMap.toLinearMap₁₂ (c x)) (g : V x →ₗ[ℝ] V x) g' (fun u s ↦ by
      simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
        using (DFunLike.congr_fun (hg u) s).symm) _

end Hom

section End

variable (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)

/-- *The Dirac operator read through a frame.* Let {lean}`τ` be a linear isometry from the tangent
space at {lean}`x` onto an inner product space {lean}`U`, and {lean}`κ` an additive map from the
fibre at {lean}`x` to {lean}`W` carrying the Clifford multiplication {lean}`c` to a multiplication
{lean}`c₀` on {lean}`W`, $`\kappa (c(v) s) = c_0(\tau v) (\kappa s)`. Then for every orthonormal
basis $`e_i` of {lean}`U`,
$`\kappa (D \sigma) = \sum_i c_0(e_i) \kappa (\nabla_{\tau^{-1} e_i} \sigma)` at {lean}`x`. For a
Clifford frame $`(\tau, \kappa)` at {lean}`x` this reads the Dirac operator in a model Clifford
module. -/
theorem map_diracOperator_eq_sum {x : M} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {W : Type*} [AddCommMonoid W] {G : Type*} [FunLike G (V x) W]
    [AddMonoidHomClass G (V x) W] (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : G) (c₀ : U → W → W)
    (hκc : ∀ v s, κ (c x v s) = c₀ (τ v) (κ s)) (σ : Π y : M, V y) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ U) :
    κ (cov.diracOperator c σ x) = ∑ i, c₀ (e i) (κ (cov σ x (τ.symm (e i)))) := by
  rw [diracOperator_eq_sum cov c σ x (e.map τ.symm), map_sum]
  simp [hκc]

/-! ### Gradings -/

/-- *The Dirac operator exchanges the eigenspaces of a grading.* Let {lean}`γ` be an endomorphism of
the fibre at {lean}`x` anticommuting with Clifford multiplication, $`\gamma c(v) = -c(v) \gamma`. If
every covariant derivative $`\nabla_w \sigma` at {lean}`x` is an eigenvector of {lean}`γ` with
eigenvalue {lean}`a`, then $`D \sigma` at {lean}`x` is an eigenvector with eigenvalue $`-a`. For a
parallel grading {lean}`γ` and a section {lean}`σ` of its $`\pm1`-eigenbundle, $`\nabla\sigma` lies
in the same eigenbundle, so $`D \sigma` lies in the other one: this is the block form of the Dirac
operator of a graded Clifford module. -/
theorem apply_diracOperator_eq_neg_smul {x : M} (γ : Module.End ℝ (V x)) (a : ℝ)
    (hc : ∀ (v : TangentSpace I x) (s : V x), γ (c x v s) = -c x v (γ s))
    (hσ : ∀ w, γ (cov σ x w) = a • cov σ x w) :
    γ (cov.diracOperator c σ x) = -(a • cov.diracOperator c σ x) := by
  -- `γ` intertwines the Clifford pairing with its negative, and `γ ∘ ∇σ = a • ∇σ` at `x`.
  have hA : γ ∘ₗ (cov σ x).toLinearMap = a • (cov σ x).toLinearMap :=
    LinearMap.ext fun w ↦ by
      rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hσ, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe]
  have h := LinearMap.metricTraceCompl₂_comp (ContinuousLinearMap.toLinearMap₁₂ (c x))
    (ContinuousLinearMap.toLinearMap₁₂ (c x)) γ (-γ) (fun u s ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, LinearMap.neg_apply, hc,
        neg_neg]) (cov σ x).toLinearMap
  rw [hA, map_smul, LinearMap.neg_apply] at h
  rw [diracOperator_def, h, neg_neg]

/-! ### Naturality between bundles -/

section Naturality

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle F' W]
  (covW : _root_.CovariantDerivative I F' W)
  (cW : Π x : M, TangentSpace I x →L[ℝ] W x →L[ℝ] W x)
  (L : Π x : M, V x →ₗ[ℝ] W x)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- If {lean}`L` intertwines the connections along {lean}`σ` at {lean}`x`,
$`\nabla^W (L \sigma) = L \nabla^V \sigma`, then the covariant derivative of $`L \sigma` at
{lean}`x` is $`L \circ \nabla\sigma` as a linear map. -/
private theorem toLinearMap_covariantDerivative_eq_comp {x : M}
    (hL : ∀ w, covW (fun y ↦ L y (σ y)) x w = L x (cov σ x w)) :
    (covW (fun y ↦ L y (σ y)) x).toLinearMap = L x ∘ₗ (cov σ x).toLinearMap :=
  LinearMap.ext fun w ↦ by
    rw [ContinuousLinearMap.coe_coe, hL, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

/-- *Naturality of the Dirac operator.* Let {lean}`L` be a fibrewise linear map from {lean}`V` to
{lean}`W` which intertwines the Clifford multiplications at {lean}`x`, $`L c_V(v) = c_W(v) L`, and
the connections along {lean}`σ` at {lean}`x`, $`\nabla^W (L \sigma) = L \nabla^V \sigma`. Then
$`D_W (L \sigma) = L (D_V \sigma)` at {lean}`x`. For {lean}`L` a gauge transformation commuting with
the Clifford multiplication, and $`\nabla^W` the transformed connection, this is the gauge
covariance of the Dirac operator. -/
theorem diracOperator_linearMap_apply {x : M}
    (hc : ∀ (v : TangentSpace I x) (s : V x), L x (c x v s) = cW x v (L x s))
    (hL : ∀ w, covW (fun y ↦ L y (σ y)) x w = L x (cov σ x w)) :
    covW.diracOperator cW (fun y ↦ L y (σ y)) x = L x (cov.diracOperator c σ x) := by
  rw [diracOperator_def, diracOperator_def,
    toLinearMap_covariantDerivative_eq_comp cov covW L hL]
  exact LinearMap.metricTraceCompl₂_comp (ContinuousLinearMap.toLinearMap₁₂ (c x))
    (ContinuousLinearMap.toLinearMap₁₂ (cW x)) (L x) (L x) (fun u s ↦ by
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, hc]) _

/-- *Anti-naturality of the Dirac operator.* If the fibrewise linear map {lean}`L` anticommutes with
the Clifford multiplications at {lean}`x`, $`L c_V(v) = -c_W(v) L`, and intertwines the connections
along {lean}`σ` at {lean}`x`, then $`D_W (L \sigma) = -L (D_V \sigma)` at {lean}`x`. For a parallel
grading $`\gamma` of {lean}`V` anticommuting with Clifford multiplication, such as the chirality of
an even-dimensional Clifford module, this says $`D \gamma = -\gamma D`. -/
theorem diracOperator_linearMap_apply_eq_neg {x : M}
    (hc : ∀ (v : TangentSpace I x) (s : V x), L x (c x v s) = -cW x v (L x s))
    (hL : ∀ w, covW (fun y ↦ L y (σ y)) x w = L x (cov σ x w)) :
    covW.diracOperator cW (fun y ↦ L y (σ y)) x = -L x (cov.diracOperator c σ x) := by
  rw [diracOperator_def, diracOperator_def,
    toLinearMap_covariantDerivative_eq_comp cov covW L hL, ← LinearMap.neg_apply]
  exact LinearMap.metricTraceCompl₂_comp (ContinuousLinearMap.toLinearMap₁₂ (c x))
    (ContinuousLinearMap.toLinearMap₁₂ (cW x)) (L x) (-L x) (fun u s ↦ by
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, LinearMap.neg_apply, hc,
      neg_neg]) _

end Naturality

end End

end CovariantDerivative
