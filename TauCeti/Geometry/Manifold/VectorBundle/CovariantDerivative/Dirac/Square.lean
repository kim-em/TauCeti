/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The square of a Dirac operator split along a unit vector field

Let $`D \sigma = \sum_i c(e_i) \nabla_{e_i} \sigma` be the Dirac operator of a connection $`\nabla`
and a Clifford multiplication $`c` on a vector bundle over a Riemannian manifold
({name}`CovariantDerivative.diracOperator`), and let $`T` be a vector field of unit length.
Separating the direction $`T` splits the Dirac operator as

$`D \sigma = c(T) \nabla_T \sigma + B_T \sigma`,

where the *transverse Dirac operator* $`B_T \sigma = D \sigma - c(T) \nabla_T \sigma`
({forward}`CovariantDerivative.transverseDiracOperator`) only differentiates in directions
orthogonal to $`T`: in an orthonormal basis $`(T, e_1, \ldots, e_k)` it is
$`\sum_i c(e_i) \nabla_{e_i} \sigma`
({forward}`CovariantDerivative.transverseDiracOperator_eq_sum`).

On a product $`X = S^1 \times Y` with the product metric and $`T = \partial_s`, this is the
splitting $`D = c(ds) \nabla_T + B_A` of the Seiberg–Witten Dirac operator, and its square is

$`D^2 = -\nabla_T^2 + B_T^2 + c(T) \sum_i c(e_i) R(T, e_i)`,

where $`e_i` completes $`T` to an orthonormal frame and $`R` is the curvature of $`\nabla`
({name}`CovariantDerivative.curvatureOperator`). For the spin connection of a unitary connection
$`A` on the determinant line, the Riemannian part of $`R(T, e_i)` vanishes on a product and
$`R(T, e_i) = F_A(T, e_i) / 2`, so that the last term is $`(1 / 2) c_2(ds \land \iota_T F_A)`; that
identification of the curvature is not made here. The pairing of this term with a Seiberg–Witten
spinor is computed in
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Product.Energy")}`TauCeti.SeibergWitten.re_inner_I_div_two_smul_ι_mul_ι_twoVectorContraction`.

The identity rests on two properties of the product, assumed here at a single point $`x`:

* Clifford multiplication by $`T` anticommutes with Clifford multiplication by covectors
  orthogonal to $`T` and squares to $`-1`: the Clifford relation
  $`c(u) c(T) + c(T) c(u) = -2 \langle u, T \rangle`, together with $`\|T x\| = 1`;
* $`c(T)` is parallel, $`\nabla (c(T) \tau) = c(T) \nabla \tau`, which holds when $`T` is parallel
  and $`c` is compatible with $`\nabla` and the Levi-Civita connection.

Under these, Clifford multiplication by $`T` anticommutes with the Dirac operator up to a derivative
along $`T`: $`D(c(T) \tau) = -c(T) D \tau - 2 \nabla_T \tau`
({forward}`CovariantDerivative.diracOperator_clifford_eq`), and it anticommutes with the transverse
Dirac operator, $`B_T (c(T) \tau) = -c(T) B_T \tau`
({forward}`CovariantDerivative.transverseDiracOperator_clifford_eq`). Expanding $`D(D \sigma)` then
gives

$`D^2 \sigma = -\nabla_T \nabla_T \sigma + B_T(B_T \sigma) + c(T) (\nabla_T(B_T \sigma) - B_T(\nabla_T \sigma))`

({forward}`CovariantDerivative.diracOperator_diracOperator_eq`). The commutator of $`\nabla_T` with
$`B_T` is a curvature term: if near $`x` the fields $`T, e_1, \ldots, e_k` form an orthonormal
frame, each $`c(e_i)` is parallel along $`T` at $`x` and the brackets $`[T, e_i]` vanish at $`x`, as
for the coordinate field $`\partial_s` and fields lifted from $`Y`, then

$`\nabla_T(B_T \sigma) - B_T(\nabla_T \sigma) = \sum_i c(e_i) R(T, e_i) \sigma`

at $`x` ({forward}`CovariantDerivative.covariantDerivative_transverseDiracOperator_sub_eq_sum`), and
the square of the Dirac operator is the displayed product formula
({forward}`CovariantDerivative.diracOperator_diracOperator_eq_sum_curvatureOperator`).

## Main definitions

* {forward}`CovariantDerivative.transverseDiracOperator`: the transverse Dirac operator
  $`B_T \sigma = D \sigma - c(T) \nabla_T \sigma`.

## Main results

* {forward}`CovariantDerivative.transverseDiracOperator_eq_sum`:
  $`B_T \sigma = \sum_i c(e_i) \nabla_{e_i} \sigma` in an orthonormal basis
  $`(T, e_1, \ldots, e_k)`.
* {forward}`CovariantDerivative.transverseDiracOperator_add`,
  {forward (full := CovariantDerivative.transverseDiracOperator_smul)}`transverseDiracOperator_smul`
  and their companions: linearity and the Leibniz rule
  $`B_T(f \sigma) = f B_T \sigma + c(\operatorname{grad} f) \sigma - df(T) c(T) \sigma`.
* {forward}`CovariantDerivative.diracOperator_clifford_eq`:
  $`D(c(T) \tau) = -c(T) D \tau - 2 \nabla_T \tau`.
* {forward}`CovariantDerivative.transverseDiracOperator_clifford_eq`:
  $`B_T (c(T) \tau) = -c(T) B_T \tau` for a unit vector $`T`.
* {forward}`CovariantDerivative.diracOperator_diracOperator_eq`:
  $`D^2 \sigma = -\nabla_T \nabla_T \sigma + B_T^2 \sigma + c(T) (\nabla_T(B_T \sigma) - B_T(\nabla_T \sigma))`.
* {forward}`CovariantDerivative.covariantDerivative_transverseDiracOperator_sub_eq_sum`: the
  commutator $`\nabla_T B_T - B_T \nabla_T` is $`\sum_i c(e_i) R(T, e_i)` in a frame commuting with
  $`T`.
* {forward}`CovariantDerivative.diracOperator_diracOperator_eq_sum_curvatureOperator`:
  $`D^2 \sigma = -\nabla_T \nabla_T \sigma + B_T^2 \sigma + c(T) \sum_i c(e_i) R(T, e_i) \sigma`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 and §8 (Dirac operators of Clifford bundles and their squares).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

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
  (cov : _root_.CovariantDerivative I F V)
  (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
  (T : Π x : M, TangentSpace I x)
  {σ τ : Π y : M, V y}

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The *transverse Dirac operator* $`B_T \sigma = D \sigma - c(T) \nabla_T \sigma` of a connection
$`\nabla` and a Clifford multiplication {lean}`c`, along a vector field {lean}`T`. When {lean}`T`
has unit length, it is the part of the Dirac operator differentiating orthogonally to {lean}`T`: in
an orthonormal basis $`(T, e_1, \ldots, e_k)` it is $`\sum_i c(e_i) \nabla_{e_i} \sigma`
({forward}`transverseDiracOperator_eq_sum`). -/
def transverseDiracOperator (σ : Π y : M, V y) (x : M) : V x :=
  cov.diracOperator c σ x - c x (T x) (cov σ x (T x))

theorem transverseDiracOperator_def (σ : Π y : M, V y) (x : M) :
    cov.transverseDiracOperator c T σ x =
      cov.diracOperator c σ x - c x (T x) (cov σ x (T x)) :=
  (rfl)

/-- *Splitting the Dirac operator along {lean}`T`.* $`D \sigma = c(T) \nabla_T \sigma + B_T \sigma`.
-/
theorem diracOperator_eq_add_transverseDiracOperator (σ : Π y : M, V y) (x : M) :
    cov.diracOperator c σ x =
      c x (T x) (cov σ x (T x)) + cov.transverseDiracOperator c T σ x := by
  rw [transverseDiracOperator_def, add_sub_cancel]

/-- The transverse Dirac operator of the zero section is zero. -/
@[simp]
theorem transverseDiracOperator_zero [VectorBundle ℝ F V] (x : M) :
    cov.transverseDiracOperator c T (0 : Π y : M, V y) x = 0 := by
  simp [transverseDiracOperator_def]

/-- The transverse Dirac operator of a section whose covariant derivative vanishes at {lean}`x`
vanishes at {lean}`x`. -/
theorem transverseDiracOperator_eq_zero_of_eq_zero (x : M) (hσ : cov σ x = 0) :
    cov.transverseDiracOperator c T σ x = 0 := by
  simp [transverseDiracOperator_def, cov.diracOperator_eq_zero_of_eq_zero c x hσ, hσ]

/-- The transverse Dirac operator is additive on sections differentiable at the point. -/
theorem transverseDiracOperator_add {x : M} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    cov.transverseDiracOperator c T (σ + τ) x =
      cov.transverseDiracOperator c T σ x + cov.transverseDiracOperator c T τ x := by
  simp only [transverseDiracOperator_def, cov.diracOperator_add c hσ hτ,
    cov.isCovariantDerivativeOnUniv.add hσ hτ, add_apply, map_add]
  abel

/-- The transverse Dirac operator commutes with multiplication of a differentiable section by a
constant. -/
theorem transverseDiracOperator_const_smul {x : M} (a : ℝ) (hσ : MDiffAt (T% σ) x) :
    cov.transverseDiracOperator c T (a • σ) x = a • cov.transverseDiracOperator c T σ x := by
  simp only [transverseDiracOperator_def, cov.diracOperator_const_smul c a hσ,
    cov.isCovariantDerivativeOnUniv.smul_const a hσ, smul_apply, map_smul, smul_sub]

/-- The transverse Dirac operator commutes with negation of a differentiable section. -/
theorem transverseDiracOperator_neg {x : M} (hσ : MDiffAt (T% σ) x) :
    cov.transverseDiracOperator c T (-σ) x = -cov.transverseDiracOperator c T σ x := by
  rw [← neg_one_smul ℝ σ, cov.transverseDiracOperator_const_smul c T (-1) hσ, neg_one_smul]

/-- The transverse Dirac operator commutes with differences of differentiable sections. -/
theorem transverseDiracOperator_sub [VectorBundle ℝ F V] {x : M} (hσ : MDiffAt (T% σ) x)
    (hτ : MDiffAt (T% τ) x) :
    cov.transverseDiracOperator c T (σ - τ) x =
      cov.transverseDiracOperator c T σ x - cov.transverseDiracOperator c T τ x := by
  rw [sub_eq_add_neg, cov.transverseDiracOperator_add c T hσ (mdifferentiableAt_neg_section hτ),
    cov.transverseDiracOperator_neg c T hτ, sub_eq_add_neg]

/-- *The Leibniz rule for the transverse Dirac operator.* For a function {lean}`f` and a section
{lean}`σ`, both differentiable at {lean}`x`,
$`B_T(f \sigma) = f B_T \sigma + c(\operatorname{grad} f) \sigma - df(T) c(T) \sigma`: the
commutator of $`B_T` with multiplication by {lean}`f` is Clifford multiplication by the part
$`\operatorname{grad} f - df(T) T` of the gradient transverse to a unit vector {lean}`T`. -/
theorem transverseDiracOperator_smul [IsManifold I 1 M] {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (hσ : MDiffAt (T% σ) x) :
    cov.transverseDiracOperator c T (f • σ) x =
      f x • cov.transverseDiracOperator c T σ x +
        c x (TauCeti.Manifold.mgradient I f x) (σ x) - d% f x (T x) • c x (T x) (σ x) := by
  simp only [transverseDiracOperator_def, cov.diracOperator_smul c hf hσ,
    cov.isCovariantDerivativeOnUniv.leibniz hσ hf, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  module

/-- *The transverse Dirac operator in an orthonormal frame.* If {lean}`b` is an orthonormal basis of
the tangent space at {lean}`x`, indexed by {lean}`Option ι`, whose vector {lean}`b none` is
{lean}`T x`, then $`B_T \sigma = \sum_i c(b(i)) \nabla_{b(i)} \sigma`, the sum running over the
remaining basis vectors.
-/
theorem transverseDiracOperator_eq_sum (σ : Π y : M, V y) {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x)) (hb : b none = T x) :
    cov.transverseDiracOperator c T σ x = ∑ i, c x (b (some i)) (cov σ x (b (some i))) := by
  rw [transverseDiracOperator_def, diracOperator_eq_sum cov c σ x b, Fintype.sum_option, hb,
    add_sub_cancel_left]

/-- *Clifford multiplication by {lean}`T` anticommutes with the Dirac operator up to $`\nabla_T`.*
Suppose that at {lean}`x` Clifford multiplication satisfies the Clifford relation
$`c(u) c(T) + c(T) c(u) = -2 \langle u, T \rangle` with {lean}`T`, and that $`c(T)` is parallel at
{lean}`x`, $`\nabla (c(T) \tau) = c(T) \nabla \tau`. Then
$`D(c(T) \tau) = -c(T) D \tau - 2 \nabla_T \tau` at {lean}`x`. -/
theorem diracOperator_clifford_eq {x : M}
    (hc : ∀ u w, c x u (c x (T x) w) + c x (T x) (c x u w) = -(2 * ⟪u, T x⟫) • w)
    (hT : cov (fun y ↦ c y (T y) (τ y)) x = c x (T x) ∘L cov τ x) :
    cov.diracOperator c (fun y ↦ c y (T y) (τ y)) x =
      -c x (T x) (cov.diracOperator c τ x) - (2 : ℝ) • cov τ x (T x) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- Each term `c(eᵢ) c(T) ∇_{eᵢ} τ` is `-c(T) c(eᵢ) ∇_{eᵢ} τ - 2 ⟪eᵢ, T⟫ ∇_{eᵢ} τ`, and the
  -- second parts sum to `-2 ∇_T τ` since `T = ∑ᵢ ⟪eᵢ, T⟫ eᵢ`.
  have hterm (i) : c x (b i) (c x (T x) (cov τ x (b i))) =
      -c x (T x) (c x (b i) (cov τ x (b i))) - (2 : ℝ) • cov τ x (⟪b i, T x⟫ • b i) := by
    rw [map_smul, smul_smul]
    linear_combination (norm := module) hc (b i) (cov τ x (b i))
  rw [diracOperator_eq_sum cov c _ x b, diracOperator_eq_sum cov c τ x b, hT]
  simp only [ContinuousLinearMap.comp_apply, hterm, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← map_sum, ← Finset.smul_sum, b.sum_repr']

omit [FiniteDimensional ℝ E] in
/-- Under the Clifford relation with {lean}`T`, Clifford multiplication by a unit vector {lean}`T x`
squares to $`-1`. -/
private theorem clifford_clifford_self_eq_neg {x : M} (hTx : ‖T x‖ = 1)
    (hc : ∀ u w, c x u (c x (T x) w) + c x (T x) (c x u w) = -(2 * ⟪u, T x⟫) • w) (w : V x) :
    c x (T x) (c x (T x) w) = -w := by
  have h := hc (T x) w
  rw [real_inner_self_eq_norm_sq, hTx] at h
  linear_combination (norm := module) (2⁻¹ : ℝ) • h

/-- *Clifford multiplication by a unit vector anticommutes with the transverse Dirac operator.*
Suppose that at {lean}`x` the vector {lean}`T x` has unit length, Clifford multiplication satisfies
the Clifford relation $`c(u) c(T) + c(T) c(u) = -2 \langle u, T \rangle` with {lean}`T`, and $`c(T)`
is parallel on the section {lean}`τ`, $`\nabla (c(T) \tau) = c(T) \nabla \tau`. Then
$`B_T (c(T) \tau) = -c(T) B_T \tau` at {lean}`x`. -/
theorem transverseDiracOperator_clifford_eq {x : M} (hTx : ‖T x‖ = 1)
    (hc : ∀ u w, c x u (c x (T x) w) + c x (T x) (c x u w) = -(2 * ⟪u, T x⟫) • w)
    (hT : cov (fun y ↦ c y (T y) (τ y)) x = c x (T x) ∘L cov τ x) :
    cov.transverseDiracOperator c T (fun y ↦ c y (T y) (τ y)) x =
      -c x (T x) (cov.transverseDiracOperator c T τ x) := by
  have hsq := clifford_clifford_self_eq_neg c T hTx hc
  rw [transverseDiracOperator_def, cov.diracOperator_clifford_eq c T hc hT, hT,
    ContinuousLinearMap.comp_apply, hsq, transverseDiracOperator_def, map_sub, hsq]
  module

/-- *The square of the Dirac operator split along a unit vector field.* Suppose that at {lean}`x`
the vector {lean}`T x` has unit length, Clifford multiplication satisfies the Clifford relation
$`c(u) c(T) + c(T) c(u) = -2 \langle u, T \rangle` with {lean}`T`, and $`c(T)` is parallel on the
section $`\nabla_T \sigma`. If $`c(T) \nabla_T \sigma` and $`B_T \sigma` are differentiable at
{lean}`x`, then at {lean}`x`

$`D(D \sigma) = -\nabla_T \nabla_T \sigma + B_T(B_T \sigma) + c(T) (\nabla_T(B_T \sigma) - B_T(\nabla_T \sigma))`.
-/
theorem diracOperator_diracOperator_eq {x : M} (hTx : ‖T x‖ = 1)
    (hc : ∀ u w, c x u (c x (T x) w) + c x (T x) (c x u w) = -(2 * ⟪u, T x⟫) • w)
    (hT : cov (fun y ↦ c y (T y) (cov σ y (T y))) x =
      c x (T x) ∘L cov (fun y ↦ cov σ y (T y)) x)
    (h₁ : MDiffAt (T% (fun y ↦ c y (T y) (cov σ y (T y)))) x)
    (h₂ : MDiffAt (T% (cov.transverseDiracOperator c T σ)) x) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      -cov (fun y ↦ cov σ y (T y)) x (T x) +
        cov.transverseDiracOperator c T (cov.transverseDiracOperator c T σ) x +
          c x (T x) (cov (cov.transverseDiracOperator c T σ) x (T x) -
            cov.transverseDiracOperator c T (fun y ↦ cov σ y (T y)) x) := by
  have hsq := clifford_clifford_self_eq_neg c T hTx hc
  have hD : cov.diracOperator c σ =
      (fun y ↦ c y (T y) (cov σ y (T y))) + cov.transverseDiracOperator c T σ :=
    funext fun y ↦ cov.diracOperator_eq_add_transverseDiracOperator c T σ y
  rw [hD, cov.diracOperator_add c h₁ h₂, cov.diracOperator_clifford_eq c T hc hT,
    cov.diracOperator_eq_add_transverseDiracOperator c T (fun y ↦ cov σ y (T y)) x,
    cov.diracOperator_eq_add_transverseDiracOperator c T (cov.transverseDiracOperator c T σ) x,
    map_add, hsq, map_sub]
  module

/-- *The commutator of $`\nabla_T` with the transverse Dirac operator is a curvature term.* Let
$`e_1, \ldots, e_k` be vector fields which, together with {lean}`T`, form an orthonormal frame near
{lean}`x`. Suppose that at {lean}`x` each $`c(e_i)` is parallel along {lean}`T` on the section
$`\nabla_{e_i} \sigma` and each bracket $`[T, e_i]` vanishes. If $`B_T \sigma` and the sections
$`c(e_i) \nabla_{e_i} \sigma` are differentiable at {lean}`x`, then at {lean}`x`

$`\nabla_T(B_T \sigma) - B_T(\nabla_T \sigma) = \sum_i c(e_i) R(T, e_i) \sigma`. -/
theorem covariantDerivative_transverseDiracOperator_sub_eq_sum [VectorBundle ℝ F V]
    {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y) {x : M}
    (hframe : ∀ᶠ y in 𝓝 x, ∃ b : OrthonormalBasis (Option ι) ℝ (TangentSpace I y),
      b none = T y ∧ ∀ i, b (some i) = e i y)
    (hpar : ∀ i, cov (fun y ↦ c y (e i y) (cov σ y (e i y))) x (T x) =
      c x (e i x) (cov (fun y ↦ cov σ y (e i y)) x (T x)))
    (hbr : ∀ i, VectorField.mlieBracket I T (e i) x = 0)
    (hdiff : ∀ i, MDiffAt (T% (fun y ↦ c y (e i y) (cov σ y (e i y)))) x)
    (hB : MDiffAt (T% (cov.transverseDiracOperator c T σ)) x) :
    cov (cov.transverseDiracOperator c T σ) x (T x) -
        cov.transverseDiracOperator c T (fun y ↦ cov σ y (T y)) x =
      ∑ i, c x (e i x) (curvatureOperator cov T (e i) σ x) := by
  -- Near `x` the transverse Dirac operator of `σ` is the frame sum `∑ᵢ c(eᵢ) ∇_{eᵢ} σ`.
  set S : ι → Π y : M, V y := fun i y ↦ c y (e i y) (cov σ y (e i y)) with hS
  have hsum : ∀ᶠ y in 𝓝 x, cov.transverseDiracOperator c T σ y = (∑ i, S i) y := by
    filter_upwards [hframe] with y ⟨b, hb, he⟩
    rw [cov.transverseDiracOperator_eq_sum c T σ b hb, Finset.sum_apply]
    simp only [he, hS]
  have hsumdiff : MDiffAt (T% (∑ i, S i)) x := by
    simpa [Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ) fun i _ ↦ hdiff i
  obtain ⟨b, hb, he⟩ := hframe.self_of_nhds
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hB hsumdiff univ_mem hsum,
    cov.isCovariantDerivativeOnUniv.sum fun i _ ↦ hdiff i,
    cov.transverseDiracOperator_eq_sum c T _ b hb]
  simp only [he, FunLike.coe_sum, Finset.sum_apply, hpar, ← Finset.sum_sub_distrib,
    ← map_sub, curvatureOperator_def, hbr, map_zero, sub_zero]

/-- *The square of the Dirac operator on a product.* Let {lean}`T` be a vector field and
$`e_1, \ldots, e_k` vector fields forming with {lean}`T` an orthonormal frame near {lean}`x`.
Suppose that at {lean}`x` Clifford multiplication satisfies the Clifford relation
$`c(u) c(T) + c(T) c(u) = -2 \langle u, T \rangle` with {lean}`T`, that $`c(T)` is parallel on
$`\nabla_T \sigma` and each $`c(e_i)` parallel along {lean}`T` on $`\nabla_{e_i} \sigma`, and that
the brackets $`[T, e_i]` vanish. Under the differentiability hypotheses at {lean}`x`, the square of
the Dirac operator is

$`D(D \sigma) = -\nabla_T \nabla_T \sigma + B_T(B_T \sigma) + c(T) \sum_i c(e_i) R(T, e_i) \sigma`

at {lean}`x`. These are the hypotheses met by the coordinate field $`T = \partial_s` of a product
$`S^1 \times Y` with the product metric, fields $`e_i` lifted from an orthonormal frame of $`Y`, and
a Clifford multiplication compatible with $`\nabla` and the Levi-Civita connection; checking them in
that setting is not done here. -/
theorem diracOperator_diracOperator_eq_sum_curvatureOperator [VectorBundle ℝ F V]
    {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y) {x : M}
    (hframe : ∀ᶠ y in 𝓝 x, ∃ b : OrthonormalBasis (Option ι) ℝ (TangentSpace I y),
      b none = T y ∧ ∀ i, b (some i) = e i y)
    (hc : ∀ u w, c x u (c x (T x) w) + c x (T x) (c x u w) = -(2 * ⟪u, T x⟫) • w)
    (hT : cov (fun y ↦ c y (T y) (cov σ y (T y))) x =
      c x (T x) ∘L cov (fun y ↦ cov σ y (T y)) x)
    (hpar : ∀ i, cov (fun y ↦ c y (e i y) (cov σ y (e i y))) x (T x) =
      c x (e i x) (cov (fun y ↦ cov σ y (e i y)) x (T x)))
    (hbr : ∀ i, VectorField.mlieBracket I T (e i) x = 0)
    (h₁ : MDiffAt (T% (fun y ↦ c y (T y) (cov σ y (T y)))) x)
    (hdiff : ∀ i, MDiffAt (T% (fun y ↦ c y (e i y) (cov σ y (e i y)))) x)
    (hB : MDiffAt (T% (cov.transverseDiracOperator c T σ)) x) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      -cov (fun y ↦ cov σ y (T y)) x (T x) +
        cov.transverseDiracOperator c T (cov.transverseDiracOperator c T σ) x +
          c x (T x) (∑ i, c x (e i x) (curvatureOperator cov T (e i) σ x)) := by
  -- The unit length of `T x` is the norm of the basis vector `b none`.
  obtain ⟨b, hb, -⟩ := hframe.self_of_nhds
  have hTx : ‖T x‖ = 1 := hb ▸ b.orthonormal.1 none
  rw [cov.diracOperator_diracOperator_eq c T hTx hc hT h₁ hB,
    cov.covariantDerivative_transverseDiracOperator_sub_eq_sum c T e hframe hpar hbr hdiff hB]

end CovariantDerivative
