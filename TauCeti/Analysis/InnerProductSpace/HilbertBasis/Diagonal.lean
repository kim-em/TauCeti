/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import Mathlib.Analysis.Normed.Group.Tannery
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagonal operators in a Hilbert basis

A Hilbert basis $`b` (a {name}`HilbertBasis` of $`E` over $`\mathbb{k}` indexed by $`\iota`)
identifies $`E` isometrically with $`\mathcal{l}^2(\iota, \mathbb{k})` through
{name}`HilbertBasis.repr` of $`b`. A bounded family $`m \in \mathcal{l}^{\infty}(\iota, \mathbb{k})`
then defines the *diagonal operator* {forward}`HilbertBasis.diagonal` of $`b` at $`m` on $`E`, which
multiplies the $`i`-th coordinate by $`m(i)`: it is the diagonal operator {name}`lp.diagonalCLM`
$`m` transported along {name}`HilbertBasis.repr` of $`b`. The map
$`m \mapsto \operatorname{diagonal}(b, m)` is a unital algebra homomorphism from
$`\mathcal{l}^{\infty}(\iota, \mathbb{k})` to the bounded operators on $`E`, so any two diagonal
operators commute. The operator norm of $`\operatorname{diagonal}(b, m)` is the supremum norm of
$`m`, the operator determines $`m`, and it acts on the basis vectors by
$`\operatorname{diagonal}(b, m)(b(i)) = m(i) \cdot b(i)`. The adjoint of
$`\operatorname{diagonal}(b, m)` is the diagonal operator with the conjugate entries
$`\operatorname{star}(m)`, so a diagonal operator with real entries is self-adjoint.

Diagonal operators are continuous in their entries for the strong operator topology on bounded sets:
if $`m_a \to m` pointwise on $`\iota` and $`\|m_a\| \le C`, then
$`\operatorname{diagonal}(b, m_a)(x) \to \operatorname{diagonal}(b, m)(x)` for every $`x`
({forward}`HilbertBasis.tendsto_diagonal_apply`). Fourier multipliers on $`L^2` of the torus are the
diagonal operators in the Fourier basis.

A diagonal operator is compact exactly when its entries tend to zero along the cofinite filter
({forward}`HilbertBasis.isCompactOperator_diagonal_iff`): it is then the operator-norm limit of its
finite truncations, and conversely the entries are the eigenvalues of the orthonormal eigenvectors
$`b(i)`, which tend to zero for a compact operator.

## Main declarations

* {forward}`HilbertBasis.diagonal`: the algebra homomorphism
  $`m \mapsto \operatorname{diagonal}(b, m)`.
* {forward}`HilbertBasis.repr_diagonal`: the coordinates of $`\operatorname{diagonal}(b, m)(x)` are
  $`m(i) \cdot \operatorname{repr}(b, x)(i)`.
* {forward}`HilbertBasis.diagonal_apply_self`:
  $`\operatorname{diagonal}(b, m)(b(i)) = m(i) \cdot b(i)`.
* {forward}`HilbertBasis.hasSum_diagonal`: the expansion of $`\operatorname{diagonal}(b, m)(x)` in
  the basis.
* {forward}`HilbertBasis.norm_diagonal`: $`\|\operatorname{diagonal}(b, m)\| = \|m\|`.
* {forward}`HilbertBasis.diagonal_injective`: the entries are determined by the operator.
* {forward}`HilbertBasis.adjoint_diagonal`, {forward}`HilbertBasis.isSelfAdjoint_diagonal`: the
  adjoint of $`\operatorname{diagonal}(b, m)` is
  $`\operatorname{diagonal}(b, \operatorname{star}(m))`.
* {forward}`HilbertBasis.tendsto_diagonal_apply`: strong continuity in the entries.
* {forward}`HilbertBasis.isCompactOperator_diagonal_iff`: compactness of a diagonal operator.
-/

public section

noncomputable section

open Filter Topology
open scoped lp ENNReal

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (b : HilbertBasis ι 𝕜 E)

/-- The *diagonal operator* in the Hilbert basis {lean}`b` with bounded entries
$`m : \iota \to \mathbb{k}`: the operator multiplying the $`i`-th coordinate by $`m(i)`. It is the
diagonal operator {name}`lp.diagonalCLM` $`m` transported along the isometry
{lean}`b.repr : E ≃ ℓ²(ι, 𝕜)`, and $`m \mapsto \operatorname{diagonal}(b, m)` is a unital algebra
homomorphism from $`\mathcal{l}^{\infty}(\iota, \mathbb{k})` to the bounded operators on {lean}`E`.
-/
def diagonal : ℓ^∞(ι, 𝕜) →ₐ[𝕜] E →L[𝕜] E where
  toFun m := (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap : ℓ²(ι, 𝕜) →L[𝕜] E) ∘L
    lp.diagonalCLM (p := 2) m ∘L b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by
    ext1 x
    simp
  map_mul' m₁ m₂ := by
    ext1 x
    simp [lp.diagonalCLM_mul]
  map_zero' := by
    ext1 x
    simp
  map_add' m₁ m₂ := by
    ext1 x
    simp
  commutes' c := by
    ext1 x
    rw [Algebra.algebraMap_eq_smul_one, lp.diagonalCLM_smul, lp.diagonalCLM_one]
    simp

/-- The coordinates of {lean}`b.diagonal m x` are {lean}`m i * b.repr x i`. -/
@[simp]
theorem repr_diagonal (m : ℓ^∞(ι, 𝕜)) (x : E) (i : ι) :
    b.repr (b.diagonal m x) i = m i * b.repr x i := by
  simp [diagonal]

/-- A diagonal operator multiplies the basis vector {lean}`b i` by {lean}`m i`. -/
@[simp]
theorem diagonal_apply_self (m : ℓ^∞(ι, 𝕜)) (i : ι) : b.diagonal m (b i) = m i • b i := by
  classical
  apply b.repr.injective
  ext k
  simp only [repr_diagonal, HilbertBasis.repr_self, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- The expansion of {lean}`b.diagonal m x` in the basis: its $`i`-th term is
$`m(i) \cdot \operatorname{repr}(b, x)(i)` times $`b(i)`. -/
theorem hasSum_diagonal (m : ℓ^∞(ι, 𝕜)) (x : E) :
    HasSum (fun i ↦ (m i * b.repr x i) • b i) (b.diagonal m x) := by
  simpa using b.hasSum_repr (b.diagonal m x)

/-- The operator norm of a diagonal operator is the supremum norm of its entries. -/
@[simp]
theorem norm_diagonal (m : ℓ^∞(ι, 𝕜)) : ‖b.diagonal m‖ = ‖m‖ := by
  -- Through the isometry `b.repr`, `b.diagonal m` is the diagonal operator with entries `m`.
  have key : ∀ x, b.repr (b.diagonal m x) = lp.diagonalCLM (p := 2) m (b.repr x) := fun x ↦ by
    ext i
    simp
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun x ↦ ?_) ?_
  · rw [← LinearIsometryEquiv.norm_map b.repr, key, ← lp.norm_diagonalCLM (p := 2) m,
      ← LinearIsometryEquiv.norm_map b.repr x]
    exact ContinuousLinearMap.le_opNorm _ _
  · rw [← lp.norm_diagonalCLM (p := 2) m]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [← b.repr.apply_symm_apply y, ← key, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_opNorm _ _

/-- A diagonal operator determines its entries. -/
theorem diagonal_injective : Function.Injective (b.diagonal : ℓ^∞(ι, 𝕜) → E →L[𝕜] E) := by
  classical
  intro m₁ m₂ h
  ext i
  have h' := congrArg (fun T ↦ b.repr (T (b i)) i) h
  simpa only [repr_diagonal, HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same,
    mul_one] using h'

/-- Two diagonal operators in the same basis are equal exactly when their entries are equal. -/
@[simp]
theorem diagonal_inj {m₁ m₂ : ℓ^∞(ι, 𝕜)} : b.diagonal m₁ = b.diagonal m₂ ↔ m₁ = m₂ :=
  b.diagonal_injective.eq_iff

/-- Any two diagonal operators in the same basis commute. -/
theorem commute_diagonal (m₁ m₂ : ℓ^∞(ι, 𝕜)) : Commute (b.diagonal m₁) (b.diagonal m₂) :=
  (Commute.all m₁ m₂).map b.diagonal

/-- The adjoint of a diagonal operator is the diagonal operator with the conjugate entries. -/
theorem adjoint_diagonal [CompleteSpace E] (m : ℓ^∞(ι, 𝕜)) :
    ContinuousLinearMap.adjoint (b.diagonal m) = b.diagonal (star m) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map x, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  simp only [repr_diagonal, lp.star_apply, RCLike.inner_apply, map_mul, RCLike.star_def,
    RCLike.conj_conj]
  ring

/-- A diagonal operator with self-adjoint, that is real, entries is self-adjoint. -/
theorem isSelfAdjoint_diagonal [CompleteSpace E] {m : ℓ^∞(ι, 𝕜)} (hm : IsSelfAdjoint m) :
    IsSelfAdjoint (b.diagonal m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_diagonal, hm.star_eq]

/-- *Strong continuity of diagonal operators in the entries.* If the entries $`m(a)` are bounded
uniformly by {lean}`C` and converge pointwise on {lean}`ι` to {lean}`m₀`, then
{lean}`Tendsto (fun a ↦ b.diagonal (m a) x) l (𝓝 (b.diagonal m₀ x))` for every {lean}`x`. -/
theorem tendsto_diagonal_apply {α : Type*} {l : Filter α} {m : α → ℓ^∞(ι, 𝕜)} {m₀ : ℓ^∞(ι, 𝕜)}
    {C : ℝ} (hC : ∀ᶠ a in l, ‖m a‖ ≤ C) (hm : ∀ i, Tendsto (fun a ↦ m a i) l (𝓝 (m₀ i)))
    (x : E) : Tendsto (fun a ↦ b.diagonal (m a) x) l (𝓝 (b.diagonal m₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- Parseval's identity in the basis `b`.
  have hparseval : ∀ y : E, HasSum (fun i ↦ ‖b.repr y i‖ ^ 2) (‖y‖ ^ 2) := fun y ↦ by
    have h := lp.hasSum_norm (p := 2) (by simp) (b.repr y)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  -- The squared distance is the tail-dominated series `∑ᵢ ‖(m a i - m₀ i) xᵢ‖²`.
  have hsq : ∀ a, ‖b.diagonal (m a) x - b.diagonal m₀ x‖ ^ 2 =
      ∑' i, ‖(m a i - m₀ i) * b.repr x i‖ ^ 2 := fun a ↦ by
    rw [← (hparseval _).tsum_eq]
    congr 1
    ext i
    simp [sub_mul]
  have hsum : Summable fun i ↦ ((C + ‖m₀‖) * ‖b.repr x i‖) ^ 2 := by
    simpa [mul_pow] using ((hparseval x).summable.mul_left ((C + ‖m₀‖) ^ 2))
  have hlim : Tendsto (fun a ↦ ∑' i, ‖(m a i - m₀ i) * b.repr x i‖ ^ 2) l (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := fun a i ↦
        ‖(m a i - m₀ i) * b.repr x i‖ ^ 2) (g := fun _ ↦ (0 : ℝ)) hsum
      (fun i ↦ by
        have h := ((hm i).sub_const (m₀ i)).mul_const (b.repr x i)
        simpa using (h.norm.pow 2))
      (hC.mono fun a ha i ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
        gcongr
        calc ‖m a i - m₀ i‖ ≤ ‖m a i‖ + ‖m₀ i‖ := norm_sub_le _ _
          _ ≤ ‖m a‖ + ‖m₀‖ := add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
              (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
          _ ≤ C + ‖m₀‖ := by gcongr)
    simpa using this
  simp_rw [← hsq] at hlim
  have := hlim.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- A diagonal operator is the bounded diagonal operator {name}`lp.diagonalCLM` $`m` on
$`\mathcal{l}^2(\iota, \mathbb{k})` conjugated by the isometry {lean}`b.repr`. -/
theorem coe_diagonal_eq_comp (m : ℓ^∞(ι, 𝕜)) :
    ⇑(b.diagonal m) = b.repr.symm ∘ lp.diagonalCLM (p := 2) m ∘ b.repr := by
  ext1 x
  apply b.repr.injective
  ext i
  simp [lp.diagonalCLM_apply]

/-- *Compact diagonal operators.* A diagonal operator {lean}`b.diagonal m` is compact if and only if
its entries $`m(i)` tend to zero along the cofinite filter. -/
theorem isCompactOperator_diagonal_iff (m : ℓ^∞(ι, 𝕜)) :
    IsCompactOperator (b.diagonal m) ↔ Tendsto (fun i ↦ m i) cofinite (𝓝 0) := by
  refine ⟨fun h ↦ h.tendsto_cofinite_of_orthonormal (T := (b.diagonal m : E →ₗ[𝕜] E))
    b.orthonormal (b.diagonal_apply_self m), fun h ↦ ?_⟩
  rw [coe_diagonal_eq_comp]
  exact ((lp.isCompactOperator_diagonalCLM m (tendsto_zero_iff_norm_tendsto_zero.1 h)).comp_clm
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

end HilbertBasis
