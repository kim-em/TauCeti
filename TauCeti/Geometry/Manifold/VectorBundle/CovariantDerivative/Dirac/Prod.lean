/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The chiral pieces of the Dirac operator of a direct sum

Let $`V_1` and $`V_2` be vector bundles over a Riemannian manifold $`M`, with connections
$`\nabla^1` and $`\nabla^2`, and let $`c` be a Clifford multiplication on the direct sum
$`V_1 \oplus V_2 = V_1 \times^b V_2` which exchanges the summands,

$`c(v) (s_1, s_2) = (c_1(v) s_2, c_2(v) s_1)`,  $`c_1(v) : V_2 \to V_1`,  $`c_2(v) : V_1 \to V_2`.

This is the situation of the spinor bundle $`W = W^+ \oplus W^-` of an even-dimensional manifold, on
which Clifford multiplication by a vector exchanges the half-spinor bundles. The Dirac operator $`D`
of the direct-sum connection $`\nabla^1 \oplus \nabla^2` ({name}`CovariantDerivative.prod`) and of
$`c` then has the block form

$`D = [[0, D^-], [D^+, 0]]`,  that is  $`D (\sigma_1, \sigma_2) = (D^- \sigma_2, D^+ \sigma_1)`

({forward}`CovariantDerivative.diracOperator_prod_apply`), with the *chiral pieces*

$`D^+ \sigma_1 = \sum_i c_2(e_i) \nabla^1_{e_i} \sigma_1` from $`V_1` to $`V_2` and
$`D^- \sigma_2 = \sum_i c_1(e_i) \nabla^2_{e_i} \sigma_2` from $`V_2` to $`V_1`,

the Dirac operators of $`(\nabla^1, c_2)` and of $`(\nabla^2, c_1)`
({name}`CovariantDerivative.diracOperator` with a multiplication between two bundles). In particular
$`D` sends sections of $`V_1` to sections of $`V_2`, $`D (\sigma_1, 0) = (0, D^+ \sigma_1)`, and
sections of $`V_2` to sections of $`V_1`, $`D (0, \sigma_2) = (D^- \sigma_2, 0)`
({forward}`CovariantDerivative.diracOperator_prod_apply_mk_zero`,
{forward}`CovariantDerivative.diracOperator_prod_apply_zero_mk`), and its square is block diagonal,

$`D^2 (\sigma_1, \sigma_2) = (D^- D^+ \sigma_1, D^+ D^- \sigma_2)`

({forward}`CovariantDerivative.diracOperator_diracOperator_prod_apply`). For the spinor bundle of a
$`\operatorname{Spin}^c` structure on a four-manifold, $`D^+` is the Dirac operator
$`D_A : \Gamma(W^+) \to \Gamma(W^-)` of the Seiberg–Witten equations, and $`D^- D^+` is the operator
of its Weitzenböck formula.

The first-order calculus of {name}`CovariantDerivative.diracOperator` applies to the chiral pieces
directly: for instance the Leibniz rule
$`D^+ (f \sigma) = f D^+ \sigma + c_2(\operatorname{grad} f) \sigma`
({name}`CovariantDerivative.diracOperator_smul`), so the principal symbol of $`D^+` at $`\xi` is
$`c_2(\xi^\sharp)`, and its ellipticity under the Clifford relation
$`c_1(v) c_2(v) = -\langle v, v \rangle`, which is the first component of the Clifford relation
$`c(v) c(v) = -\langle v, v \rangle` of $`c` on the direct sum
({name}`CovariantDerivative.eq_zero_of_diracOperator_smul_sub_eq_zero` with $`c' = c_1 x`). When
$`V_1` and $`V_2` are Riemannian, $`c_1(v)` is minus the adjoint of $`c_2(v)` and the connections
are metric and compatible with $`c` and the Levi-Civita connection, $`D^-` is a formal adjoint of
$`D^+`,
$`\int \langle D^+ \sigma_1, \sigma_2 \rangle \, dV = \int \langle \sigma_1, D^- \sigma_2 \rangle \, dV`
for smooth sections one of which has compact support
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.DifferentialOperator")}`CovariantDerivative.IsMetricCompatible.integral_inner_diracOperator_left_eq_right`
in
{module -checked}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.DifferentialOperator`).

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles and their gradings).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂]
  {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
  {c : Π x : M, TangentSpace I x →L[ℝ] V₁ x × V₂ x →L[ℝ] V₁ x × V₂ x}
  {c₁ : Π x : M, TangentSpace I x →L[ℝ] V₂ x →L[ℝ] V₁ x}
  {c₂ : Π x : M, TangentSpace I x →L[ℝ] V₁ x →L[ℝ] V₂ x}

/-- *The block form of the Dirac operator of a direct sum.* If the Clifford multiplication of
$`V_1 \oplus V_2` exchanges the summands, $`c(v) (s_1, s_2) = (c_1(v) s_2, c_2(v) s_1)`, then the
Dirac operator of $`\nabla^1 \oplus \nabla^2` and {lean}`c` is
$`D (\sigma_1, \sigma_2) = (D^- \sigma_2, D^+ \sigma_1)`, where $`D^+` is the Dirac operator of
$`(\nabla^1, c_2)` from {lean}`V₁` to {lean}`V₂` and $`D^-` that of $`(\nabla^2, c_1)` from
{lean}`V₂` to {lean}`V₁`. -/
theorem diracOperator_prod_apply (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1))
    (σ : Π x, V₁ x × V₂ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c σ x =
      (cov₂.diracOperator c₁ (fun y ↦ (σ y).2) x, cov₁.diracOperator c₂ (fun y ↦ (σ y).1) x) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [diracOperator_eq_sum _ _ _ x b, diracOperator_eq_sum _ _ _ x b,
    diracOperator_eq_sum _ _ _ x b]
  simp only [hc, prod_apply]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- *The Dirac operator of a direct sum sends {lean}`V₁` to {lean}`V₂`.* Under the hypotheses of
{name}`CovariantDerivative.diracOperator_prod_apply`, $`D (\sigma_1, 0) = (0, D^+ \sigma_1)`. -/
theorem diracOperator_prod_apply_mk_zero [VectorBundle ℝ F₂ V₂]
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1)) (σ₁ : Π x, V₁ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c (fun y ↦ (σ₁ y, 0)) x = (0, cov₁.diracOperator c₂ σ₁ x) := by
  rw [diracOperator_prod_apply hc]
  exact Prod.ext (cov₂.diracOperator_zero c₁ x) rfl

/-- *The Dirac operator of a direct sum sends {lean}`V₂` to {lean}`V₁`.* Under the hypotheses of
{name}`CovariantDerivative.diracOperator_prod_apply`, $`D (0, \sigma_2) = (D^- \sigma_2, 0)`. -/
theorem diracOperator_prod_apply_zero_mk [VectorBundle ℝ F₁ V₁]
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1)) (σ₂ : Π x, V₂ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c (fun y ↦ (0, σ₂ y)) x = (cov₂.diracOperator c₁ σ₂ x, 0) := by
  rw [diracOperator_prod_apply hc]
  exact Prod.ext rfl (cov₁.diracOperator_zero c₂ x)

/-- *The square of the Dirac operator of a direct sum is block diagonal.* Under the hypotheses of
{name}`CovariantDerivative.diracOperator_prod_apply`,
$`D^2 (\sigma_1, \sigma_2) = (D^- D^+ \sigma_1, D^+ D^- \sigma_2)`. -/
theorem diracOperator_diracOperator_prod_apply
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1)) (σ : Π x, V₁ x × V₂ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c ((cov₁.prod cov₂).diracOperator c σ) x =
      (cov₂.diracOperator c₁ (cov₁.diracOperator c₂ (fun y ↦ (σ y).1)) x,
        cov₁.diracOperator c₂ (cov₂.diracOperator c₁ (fun y ↦ (σ y).2)) x) := by
  simp only [diracOperator_prod_apply hc]

end CovariantDerivative
