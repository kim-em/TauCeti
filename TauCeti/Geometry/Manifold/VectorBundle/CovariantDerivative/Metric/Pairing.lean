/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The pointwise inner product of covariant derivatives

For a covariant derivative $`\nabla` on a Riemannian vector bundle $`V` over a Riemannian manifold,
this file defines the pointwise inner product

$`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle = \sum_i \langle \nabla_{e_i} \sigma, \nabla_{e_i} \tau \rangle`

of the covariant derivatives of two sections, for any orthonormal basis $`e_i` of the tangent space.
It is the Hilbert–Schmidt inner product {name}`ContinuousLinearMap.hilbertSchmidtInner` of
$`\nabla\sigma` and $`\nabla\tau` at each point, so it does not depend on a basis, and
$`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle = |\nabla\sigma|^2`. For smooth
sections of a smooth bundle with a smooth connection it is a smooth function, read off in a chart
with the inverse Gram matrix of the chart frame.

## Main results

* {forward}`CovariantDerivative.innerCovariantDerivative`: the pointwise inner product
  $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle`.
* {forward}`CovariantDerivative.innerCovariantDerivative_eq_zero_of_notMem_closure_left` and
  {forward}`CovariantDerivative.innerCovariantDerivative_eq_zero_of_notMem_closure_right`:
  $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` vanishes off the closure of the
  nonzero locus of $`\sigma`, and of $`\tau`.
* {forward}`CovariantDerivative.innerCovariantDerivative_self_eq_zero_iff`:
  $`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle` vanishes exactly where
  $`\nabla\sigma` does.
* {forward}`CovariantDerivative.norm_le_sqrt_innerCovariantDerivative`: the operator norm of
  $`\nabla\sigma` is at most its Hilbert–Schmidt norm.
* {forward}`CovariantDerivative.innerCovariantDerivative_self_le_finrank_mul_norm_sq`: conversely,
  the squared Hilbert–Schmidt norm of $`\nabla\sigma` is at most $`n` times its squared operator
  norm, in dimension $`n`;
  {forward}`CovariantDerivative.innerCovariantDerivative_self_le_of_norm_le_add` turns an
  operator-norm bound $`\|\nabla\sigma\| \le a + b` into
  $`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle \le 2 n a^2 + 2 n b^2`.
* {forward}`CovariantDerivative.norm_apply_le_sqrt_innerCovariantDerivative` and
  {forward}`CovariantDerivative.norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative`: the
  covariant derivative of $`\sigma` in a direction is bounded by the Hilbert–Schmidt norm of
  $`\nabla\sigma`.
* {forward}`CovariantDerivative.contMDiff_innerCovariantDerivative`:
  $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` is smooth for smooth sections.
* {forward}`CovariantDerivative.exists_norm_sq_le_and_innerCovariantDerivative_self_le`: on a
  compact manifold, $`|\sigma|^2` and $`|\nabla\sigma|^2` are bounded for a smooth section
  $`\sigma`.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V]
  (cov : CovariantDerivative I F V) {σ τ : Π x : M, V x}

/-- The pointwise inner product
$`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle = \sum_i \langle \nabla_{e_i} \sigma, \nabla_{e_i} \tau \rangle`
of the covariant derivatives of two sections at {lean}`x`, for any orthonormal basis $`e_i` of the
tangent space ({forward}`CovariantDerivative.innerCovariantDerivative_eq_sum`): the Hilbert–Schmidt
inner product of $`\nabla\sigma` and $`\nabla\tau` at {lean}`x`. It is the inner product of
$`\nabla\sigma` and $`\nabla\tau` as sections of $`T\cdot M \otimes V`, and
$`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle = |\nabla\sigma|^2` is the squared
Hilbert–Schmidt norm of $`\nabla\sigma` at {lean}`x`. -/
def innerCovariantDerivative (σ τ : Π x : M, V x) (x : M) : ℝ :=
  (cov σ x).hilbertSchmidtInner (cov τ x)

/-- The inner product of covariant derivatives is the Hilbert–Schmidt inner product of
$`\nabla\sigma` and $`\nabla\tau`. -/
theorem innerCovariantDerivative_def (σ τ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ τ x = (cov σ x).hilbertSchmidtInner (cov τ x) :=
  (rfl)

/-- The inner product of covariant derivatives in an orthonormal basis:
$`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle = \sum_i \langle \nabla_{e_i} \sigma, \nabla_{e_i} \tau \rangle`.
-/
theorem innerCovariantDerivative_eq_sum (σ τ : Π x : M, V x) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.innerCovariantDerivative σ τ x = ∑ i, ⟪cov σ x (b i), cov τ x (b i)⟫ :=
  (cov σ x).hilbertSchmidtInner_eq_sum _ b

/-- The inner product of covariant derivatives is symmetric:
$`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle = \langle\!\langle \nabla\tau, \nabla\sigma \rangle\!\rangle`.
-/
theorem innerCovariantDerivative_comm (σ τ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ τ x = cov.innerCovariantDerivative τ σ x :=
  (cov σ x).hilbertSchmidtInner_comm _

/-- $`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle = |\nabla\sigma|^2` is
nonnegative. -/
theorem innerCovariantDerivative_self_nonneg (σ : Π x : M, V x) (x : M) :
    0 ≤ cov.innerCovariantDerivative σ σ x :=
  (cov σ x).hilbertSchmidtInner_self_nonneg

/-- The Hilbert–Schmidt norm $`\sqrt{\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle}`,
as a real number, squares back to $`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle`.
-/
theorem norm_sqrt_innerCovariantDerivative_self_sq (σ : Π x : M, V x) (x : M) :
    ‖√(cov.innerCovariantDerivative σ σ x)‖ ^ 2 = cov.innerCovariantDerivative σ σ x := by
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (cov.innerCovariantDerivative_self_nonneg σ x)]

/-- $`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle` vanishes at {lean}`x` exactly
when the covariant derivative of {lean}`σ` vanishes at {lean}`x`. -/
@[simp]
theorem innerCovariantDerivative_self_eq_zero_iff (σ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ σ x = 0 ↔ cov σ x = 0 :=
  (cov σ x).hilbertSchmidtInner_self_eq_zero_iff

/-- The operator norm of $`\nabla\sigma` at {lean}`x` is at most its Hilbert–Schmidt norm
$`\sqrt{\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle}`. -/
theorem norm_le_sqrt_innerCovariantDerivative (σ : Π x : M, V x) (x : M) :
    ‖cov σ x‖ ≤ √(cov.innerCovariantDerivative σ σ x) := by
  refine (Real.le_sqrt (norm_nonneg (cov σ x)) (cov.innerCovariantDerivative_self_nonneg σ x)).2 ?_
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.innerCovariantDerivative_eq_sum σ σ x b]
  simpa only [real_inner_self_eq_norm_sq] using
    (cov σ x).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b

/-- The squared operator norm of $`\nabla\sigma` at {lean}`x` is at most its squared Hilbert–Schmidt
norm $`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle`. -/
theorem norm_sq_le_innerCovariantDerivative (σ : Π x : M, V x) (x : M) :
    ‖cov σ x‖ ^ 2 ≤ cov.innerCovariantDerivative σ σ x := by
  calc ‖cov σ x‖ ^ 2 ≤ √(cov.innerCovariantDerivative σ σ x) ^ 2 := by
        gcongr
        exact cov.norm_le_sqrt_innerCovariantDerivative σ x
    _ = cov.innerCovariantDerivative σ σ x :=
        Real.sq_sqrt (cov.innerCovariantDerivative_self_nonneg σ x)

/-- Conversely, the squared Hilbert–Schmidt norm
$`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle` of $`\nabla\sigma` at {lean}`x` is
at most $`n \|\nabla\sigma\|^2`, for $`n` the dimension of the model space {lean}`E` and
$`\|\nabla\sigma\|` the operator norm. -/
theorem innerCovariantDerivative_self_le_finrank_mul_norm_sq (σ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ σ x ≤ Module.finrank ℝ E * ‖cov σ x‖ ^ 2 := by
  -- `⟪∇σ, ∇σ⟫` is the Hilbert–Schmidt inner product (`innerCovariantDerivative_def`), and
  -- `TangentSpace I x` is `E` by definition, so it has dimension `finrank ℝ E`.
  have h : |cov.innerCovariantDerivative σ σ x| ≤ Module.finrank ℝ E * ‖cov σ x‖ * ‖cov σ x‖ :=
    (cov σ x).abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm (cov σ x)
  linarith [le_abs_self (cov.innerCovariantDerivative σ σ x)]

/-- An operator-norm bound $`\|\nabla\sigma\| \le a + b` at {lean}`x` gives the Hilbert–Schmidt
bound $`\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle \le 2 n a^2 + 2 n b^2`, for
$`n` the dimension of the model space {lean}`E`. -/
theorem innerCovariantDerivative_self_le_of_norm_le_add (σ : Π x : M, V x) (x : M) {a b : ℝ}
    (h : ‖cov σ x‖ ≤ a + b) :
    cov.innerCovariantDerivative σ σ x ≤
      2 * Module.finrank ℝ E * a ^ 2 + 2 * Module.finrank ℝ E * b ^ 2 := by
  have hsq : ‖cov σ x‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (a - b)]
  calc cov.innerCovariantDerivative σ σ x ≤ Module.finrank ℝ E * ‖cov σ x‖ ^ 2 :=
        cov.innerCovariantDerivative_self_le_finrank_mul_norm_sq σ x
    _ ≤ Module.finrank ℝ E * (2 * a ^ 2 + 2 * b ^ 2) := by gcongr
    _ = _ := by ring

/-- The covariant derivative of {lean}`σ` in the direction {lean}`v` is bounded by the
Hilbert–Schmidt norm:
$`\|\nabla_v \sigma\| \le \sqrt{\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle} \, \|v\|`.
-/
theorem norm_apply_le_sqrt_innerCovariantDerivative (σ : Π x : M, V x) (x : M)
    (v : TangentSpace I x) :
    ‖cov σ x v‖ ≤ √(cov.innerCovariantDerivative σ σ x) * ‖v‖ :=
  (cov σ x).le_of_opNorm_le (cov.norm_le_sqrt_innerCovariantDerivative σ x) v

/-- The covariant derivative of {lean}`σ` along a vector of an orthonormal basis is bounded by the
Hilbert–Schmidt norm:
$`\|\nabla_{e_i} \sigma\| \le \sqrt{\langle\!\langle \nabla\sigma, \nabla\sigma \rangle\!\rangle}`.
-/
theorem norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative (σ : Π x : M, V x) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i : ι) :
    ‖cov σ x (b i)‖ ≤ √(cov.innerCovariantDerivative σ σ x) := by
  simpa only [b.orthonormal.1 i, mul_one] using
    cov.norm_apply_le_sqrt_innerCovariantDerivative σ x (b i)

/-- $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` vanishes where $`\nabla\sigma`
does. -/
theorem innerCovariantDerivative_eq_zero_of_apply_eq_zero_left {x : M} (h : cov σ x = 0) :
    cov.innerCovariantDerivative σ τ x = 0 := by
  simp [innerCovariantDerivative_def, h]

/-- $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` vanishes where $`\nabla\tau` does.
-/
theorem innerCovariantDerivative_eq_zero_of_apply_eq_zero_right {x : M} (h : cov τ x = 0) :
    cov.innerCovariantDerivative σ τ x = 0 := by
  simp [innerCovariantDerivative_def, h]

/-- $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` is additive in {lean}`σ` at points
where both summands are differentiable:
$`\langle\!\langle \nabla(\sigma + \sigma'), \nabla\tau \rangle\!\rangle = \langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle + \langle\!\langle \nabla\sigma', \nabla\tau \rangle\!\rangle`.
-/
theorem innerCovariantDerivative_add_left {σ' : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x)
    (hσ' : MDiffAt (T% σ') x) :
    cov.innerCovariantDerivative (σ + σ') τ x =
      cov.innerCovariantDerivative σ τ x + cov.innerCovariantDerivative σ' τ x := by
  simp only [innerCovariantDerivative_def, cov.isCovariantDerivativeOnUniv.add hσ hσ',
    ContinuousLinearMap.hilbertSchmidtInner_add_left]

/-- $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` is homogeneous in {lean}`σ` at
points where {lean}`σ` is differentiable:
$`\langle\!\langle \nabla(c \sigma), \nabla\tau \rangle\!\rangle = c \langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle`.
-/
theorem innerCovariantDerivative_const_smul_left (c : ℝ) {x : M} (hσ : MDiffAt (T% σ) x) :
    cov.innerCovariantDerivative (c • σ) τ x = c * cov.innerCovariantDerivative σ τ x := by
  simp only [innerCovariantDerivative_def, cov.isCovariantDerivativeOnUniv.smul_const c hσ,
    ContinuousLinearMap.hilbertSchmidtInner_smul_left]

variable [VectorBundle ℝ F V]

/-- $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` vanishes off the closure of the
nonzero locus of {lean}`σ`. -/
theorem innerCovariantDerivative_eq_zero_of_notMem_closure_left {x : M}
    (hx : x ∉ closure {y | σ y ≠ 0}) : cov.innerCovariantDerivative σ τ x = 0 :=
  cov.innerCovariantDerivative_eq_zero_of_apply_eq_zero_left
    (cov.apply_eq_zero_of_notMem_closure hx)

/-- $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` vanishes off the closure of the
nonzero locus of {lean}`τ`. -/
theorem innerCovariantDerivative_eq_zero_of_notMem_closure_right {x : M}
    (hx : x ∉ closure {y | τ y ≠ 0}) : cov.innerCovariantDerivative σ τ x = 0 :=
  cov.innerCovariantDerivative_eq_zero_of_apply_eq_zero_right
    (cov.apply_eq_zero_of_notMem_closure hx)

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞]

/-- The inner product $`\langle\!\langle \nabla\sigma, \nabla\tau \rangle\!\rangle` of the covariant
derivatives of two smooth sections is a smooth function. -/
theorem contMDiff_innerCovariantDerivative (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) :
    ContMDiff I 𝓘(ℝ) ∞ (cov.innerCovariantDerivative σ τ) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hσ)).hilbertSchmidtInner_bundle
    (cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hτ))

/-- On a compact manifold, the squared norm $`|\sigma|^2` and the squared norm $`|\nabla\sigma|^2`
of the covariant derivative of a smooth section {lean}`σ` are bounded by a common constant. -/
theorem exists_norm_sq_le_and_innerCovariantDerivative_self_le [CompactSpace M]
    [IsContinuousRiemannianBundle F V] (hσ : CMDiff ∞ (T% σ)) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖σ x‖ ^ 2 ≤ C ∧ cov.innerCovariantDerivative σ σ x ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_range (hσ.continuous.inner_bundle hσ.continuous)).bddAbove
  obtain ⟨B, hB⟩ :=
    (isCompact_range (cov.contMDiff_innerCovariantDerivative hσ hσ).continuous).bddAbove
  refine ⟨max (max A B) 0, le_max_right _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [← real_inner_self_eq_norm_sq]
    exact (hA (Set.mem_range_self x)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hB (Set.mem_range_self x)).trans ((le_max_right _ _).trans (le_max_left _ _))

end CovariantDerivative
