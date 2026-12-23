/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Analysis.RCLike.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Rank-one operators

The operators $`\operatorname{rankOne}_{\mathbb{k}}(u, u)` and
$`\operatorname{rankOne}_{\mathbb{k}}(v, v)` are equal exactly when $`u = c \cdot v` for some scalar
$`c` with $`\|c\| = 1`.

$`\operatorname{rankOneDivNormSq}_{\mathbb{k}}(y, x)` is the native rank-one operator
$`v \mapsto \langle x, v\rangle \cdot y`, divided by $`\|x\|^2`. It sends a nonzero $`x` to $`y` and
is zero when $`x = 0`. Its exact operator norm is $`\|y\| / \|x\|`, using total division also at
zero.

In particular, for a bounded real-linear map $`C`, the $`\mathbb{k}`-linear operator
$`\operatorname{rankOneDivNormSq}_{\mathbb{k}}(C(x), x)` agrees with $`C` on $`x` and has norm at
most $`\|C\|`. At $`x = 0`, linearity gives $`C(x) = 0`, so the agreement holds without excluding
the zero set. This is the pointwise coefficient reduction used in vector similarity principles. It
follows the replacement of a real-linear coefficient by a complex-linear one along the solution in
Step 2 of the proof of McDuff–Salamon's Theorem 2.3.5.

Sandwiching any continuous linear map $`T` with $`T x \ne 0` between
$`\operatorname{rankOneDivNormSq}_{\mathbb{k}}(u, T(x))` and
$`\operatorname{rankOne}_{\mathbb{k}}(x, v)` recovers $`\operatorname{rankOne}_{\mathbb{k}}(u, v)`
({forward}`TauCeti.rankOneDivNormSq_comp_comp_rankOne`,
{forward}`TauCeti.rankOneDivNormSq_mul_mul_rankOne`). Both
{forward (full := Continuous.rankOne)}`rankOne` and
{forward (full := TauCeti.rankOneDivNormSq)}`rankOneDivNormSq` are compact operators
({forward}`InnerProductSpace.isCompactOperator_rankOne`,
{forward}`TauCeti.isCompactOperator_rankOneDivNormSq`). A rank-one operator has rank at most one
({forward}`ContinuousLinearMap.rank_smulRight_le`, {forward}`InnerProductSpace.rank_rankOne_le`), so
a sum of $`n` of them has rank at most $`n` ({forward}`InnerProductSpace.rank_sum_rankOne_le`). For
orthonormal families $`(e_i)` and $`(f_i)` the finite partial isometries
$`\Sigma_{i \in s} e_i \otimes f_i^*` are contractions
({forward}`Orthonormal.norm_sum_rankOne_le_one`), and an operator
$`T = \Sigma_i c_i f_i \otimes e_i^*` sends $`e_k` to $`c_k f_k`
({forward}`Orthonormal.apply_eq_of_hasSum_smul_rankOne`).

For orthogonal $`x` and $`y`, the symmetrized operator
$`\xi \mapsto \langle y, \xi\rangle x + \langle x, \xi\rangle y` has operator norm $`\|x\| \|y\|`
({forward}`InnerProductSpace.norm_rankOne_add_rankOne_of_inner_eq_zero`); this is the norm of the
derivative of the projection onto a moving line.

Over the reals, the symmetric operator $`u \mapsto \langle a, u\rangle b + \langle b, u\rangle a`
sends a nonzero $`a` to a vector pairing positively with a nonzero $`b`
({forward}`TauCeti.inner_rankOne_add_rankOne_apply_pos`). This is the symmetric operator used to
build metric variations pairing positively with a given vector.

A finite sum $`\sum_j \operatorname{rankOne}_{\mathbb{k}}(f(j), g(j))`, the operator
$`u \mapsto \sum_j \langle g_j, u\rangle f_j`, has norm at most $`\sum_j \|f_j\| \|g_j\|`
({forward}`TauCeti.norm_sum_rankOne_le`), takes values in the span of the $`f_j`
({forward}`TauCeti.range_sum_rankOne_le`) and so has finite rank
({forward}`TauCeti.hasFiniteRange_sum_rankOne`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem 2.3.5, proof, Step 2 (coefficient reduction).
-/

public noncomputable section

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The self rank-one operators of two vectors agree exactly when they differ by a scalar of
norm one. For unit vectors, this characterizes equality of their line projections. -/
theorem rankOne_self_eq_rankOne_self_iff {u v : E} :
    rankOne 𝕜 u u = rankOne 𝕜 v v ↔ ∃ c : 𝕜, ‖c‖ = 1 ∧ u = c • v := by
  constructor
  · intro h
    by_cases hu : u = 0
    · have hz : rankOne 𝕜 v v = 0 := by simpa [hu] using h.symm
      have hv : v = 0 := by simpa using rankOne_eq_zero.mp hz
      exact ⟨1, norm_one, by simp [hu, hv]⟩
    obtain ⟨c, _, _, _, huv, _⟩ := exists_of_rankOne_eq_rankOne hu hu h
    have heq : ‖u‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp
      simpa only [norm_rankOne, ← pow_two] using congrArg norm h
    have hv : ‖v‖ ≠ 0 := heq ▸ norm_ne_zero_iff.mpr hu
    refine ⟨c, mul_right_cancel₀ hv ?_, huv⟩
    rw [← norm_smul, ← huv, heq, one_mul]
  · rintro ⟨c, hc, rfl⟩
    ext1 x
    simp only [rankOne_apply, inner_smul_left, smul_smul]
    rw [mul_right_comm, RCLike.conj_mul, hc]
    simp

end InnerProductSpace

namespace Continuous

open InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The rank-one operator {lean}`fun a ↦ InnerProductSpace.rankOne 𝕜 (f a) (g a)` depends
continuously on $`a` when {lean}`f` and {lean}`g` do. -/
@[fun_prop]
theorem rankOne {α : Type*} [TopologicalSpace α] {f : α → F} {g : α → E}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ InnerProductSpace.rankOne 𝕜 (f a) (g a) :=
  ((StrongDual.smulRightL 𝕜 E F).continuous.comp ((innerSL 𝕜).continuous.comp hg)).clm_apply hf

end Continuous

namespace TauCeti

open InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- The native rank-one operator divided by the squared norm of its input vector.
The inverse is total, so this operator is zero at the zero input vector. -/
def rankOneDivNormSq (y : F) (x : E) : E →L[𝕜] F :=
  ((‖x‖ : 𝕜) ^ 2)⁻¹ • rankOne 𝕜 y x

/-- The defining normalization of the native rank-one operator. -/
theorem rankOneDivNormSq_def (y : F) (x : E) :
    rankOneDivNormSq 𝕜 y x = ((‖x‖ : 𝕜) ^ 2)⁻¹ • rankOne 𝕜 y x := by
  rfl

/-- Evaluate the normalized rank-one operator using the inner-product formula. -/
theorem rankOneDivNormSq_apply (y : F) (x v : E) :
    rankOneDivNormSq 𝕜 y x v = (((‖x‖ : 𝕜) ^ 2)⁻¹ * inner 𝕜 x v) • y := by
  simp [rankOneDivNormSq, smul_smul]

@[simp]
theorem rankOneDivNormSq_zero_right (y : F) : rankOneDivNormSq 𝕜 y (0 : E) = 0 := by
  simp [rankOneDivNormSq]

@[simp]
theorem rankOneDivNormSq_zero_left (x : E) : rankOneDivNormSq 𝕜 (0 : F) x = 0 := by
  simp [rankOneDivNormSq]

/-- A nonzero input vector is sent to the prescribed output vector. -/
@[simp]
theorem rankOneDivNormSq_apply_self (y : F) {x : E} (hx : x ≠ 0) :
    rankOneDivNormSq 𝕜 y x x = y := by
  rw [rankOneDivNormSq_apply, inner_self_eq_norm_sq_to_K]
  simp [norm_ne_zero_iff.mpr hx]

/-- The exact norm formula includes the zero input case by total division. -/
@[simp]
theorem norm_rankOneDivNormSq (y : F) (x : E) :
    ‖rankOneDivNormSq 𝕜 y x‖ = ‖y‖ / ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [rankOneDivNormSq, norm_smul, norm_inv, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x), norm_rankOne]
  field_simp [norm_ne_zero_iff.mpr hx]

end TauCeti

namespace ContinuousLinearMap

/-- The rank-one operator $`z \mapsto f z \cdot y` has rank at most one. -/
theorem rank_smulRight_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).rank ≤ 1 := by
  calc _ ≤ Module.rank 𝕜 (Submodule.span 𝕜 ({y} : Set F)) :=
        Submodule.rank_mono (by
          rintro z ⟨x, rfl⟩
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y)))
    _ ≤ 1 := by simpa using rank_span_le ({y} : Set F)

end ContinuousLinearMap

namespace InnerProductSpace

/-- Every rank-one operator is compact. -/
theorem isCompactOperator_rankOne {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] (x : E) (y : F) :
    IsCompactOperator (rankOne 𝕜 x y) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton 𝕜 x)).comp_clm _

/-- A rank-one operator $`x \otimes y^*` has rank at most one. -/
theorem rank_rankOne_le {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] (x : E) (y : F) :
    (rankOne 𝕜 x y).rank ≤ 1 :=
  (innerSL 𝕜 y).rank_smulRight_le x

/-- A finite sum $`\Sigma_{i \in s} x_i \otimes y_i^*` of rank-one operators has rank at most
$`|s|`. -/
theorem rank_sum_rankOne_le {𝕜 E F ι : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] (s : Finset ι) (x : ι → E) (y : ι → F) :
    (∑ i ∈ s, rankOne 𝕜 (x i) (y i)).rank ≤ s.card := by
  rw [ContinuousLinearMap.toLinearMap_sum]
  refine (LinearMap.rank_finsetSum_le _ _).trans ?_
  calc _ ≤ ∑ _i ∈ s, (1 : Cardinal) := Finset.sum_le_sum fun i _ ↦ rank_rankOne_le _ _
    _ = s.card := by simp

end InnerProductSpace

namespace Orthonormal

open InnerProductSpace
open scoped InnerProductSpace

/-- *Partial isometries from orthonormal families are contractions.* For orthonormal families
$`(e_i)` and $`(f_i)` and a finite set {lean}`s`,
$`\left\|\sum_{i \in s} e_i \otimes f_i^*\right\| \le 1`, by Bessel's inequality. -/
theorem norm_sum_rankOne_le_one {𝕜 E F ι : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] {e : ι → F} {f : ι → E}
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) (s : Finset ι) :
    ‖∑ i ∈ s, rankOne 𝕜 (e i) (f i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hY : (∑ i ∈ s, rankOne 𝕜 (e i) (f i)) x = ∑ i ∈ s, ⟪f i, x⟫_𝕜 • e i := by simp
  have hsq : ‖(∑ i ∈ s, rankOne 𝕜 (e i) (f i)) x‖ ^ 2 = ∑ i ∈ s, ‖⟪f i, x⟫_𝕜‖ ^ 2 := by
    rw [hY, ← RCLike.ofReal_inj (K := 𝕜)]
    simp [← inner_self_eq_norm_sq_to_K, he.inner_sum, RCLike.conj_mul, -inner_conj_symm]
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (hsq ▸ hf.sum_inner_products_le x)

/-- If $`T = \Sigma_i c_i f_i \otimes e_i^*` for an orthonormal family $`(e_i)`, then
$`T e_k = c_k f_k`. -/
theorem apply_eq_of_hasSum_smul_rankOne {𝕜 E F ι : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {e : ι → E} (he : Orthonormal 𝕜 e)
    {f : ι → F} {c : ι → 𝕜} {T : E →L[𝕜] F} (hT : HasSum (fun i ↦ c i • rankOne 𝕜 (f i) (e i)) T)
    (k : ι) : T (e k) = c k • f k := by
  classical
  refine (hT.mapL (ContinuousLinearMap.apply 𝕜 F (e k))).unique ?_
  convert hasSum_ite_eq k (c k • f k) using 1
  funext i
  simp only [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply,
    orthonormal_iff_ite.1 he]
  split_ifs with h <;> simp [h]

end Orthonormal

namespace InnerProductSpace

open scoped InnerProductSpace in
/-- For orthogonal vectors {lean}`x` and {lean}`y`, the symmetrized rank-one operator
$`\xi \mapsto \langle y, \xi\rangle x + \langle x, \xi\rangle y` has operator norm $`\|x\| \|y\|`,
the norm of each of its two terms. -/
theorem norm_rankOne_add_rankOne_of_inner_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {x y : E} (h : ⟪x, y⟫_𝕜 = 0) :
    ‖rankOne 𝕜 x y + rankOne 𝕜 y x‖ = ‖x‖ * ‖y‖ := by
  apply le_antisymm
  · -- Normalize to the orthonormal pair `e = (x / ‖x‖, y / ‖y‖)`: the operator is `‖x‖ ‖y‖`
    -- times the partial isometry `e₀ ⊗ e₁* + e₁ ⊗ e₀*`, which is a contraction.
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    set e := ![((‖x‖ : 𝕜))⁻¹ • x, ((‖y‖ : 𝕜))⁻¹ • y]
    have hon : Orthonormal 𝕜 e := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> simp [e, norm_smul_inv_norm hx, norm_smul_inv_norm hy]
      · have h' : ⟪y, x⟫_𝕜 = 0 := by rw [← inner_conj_symm, h, map_zero]
        fin_cases i <;> fin_cases j <;> simp_all [e, inner_smul_left, inner_smul_right]
    have hle := hon.norm_sum_rankOne_le_one
      (hon.comp _ (Equiv.swap (0 : Fin 2) 1).injective) Finset.univ
    have heq : rankOne 𝕜 x y + rankOne 𝕜 y x =
        ((‖x‖ * ‖y‖ : ℝ) : 𝕜) • ∑ i, rankOne 𝕜 (e i) (e (Equiv.swap 0 1 i)) := by
      have hx' : (‖x‖ : 𝕜) ≠ 0 := by simpa using hx
      have hy' : (‖y‖ : 𝕜) ≠ 0 := by simpa using hy
      simp [e, Fin.sum_univ_two, smul_add, smul_smul, RCLike.algebraMap_eq_ofReal, hx', hy',
        mul_mul_mul_comm _ _ (‖x‖ : 𝕜)⁻¹, mul_comm (‖y‖ : 𝕜)⁻¹]
    rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hle
  · -- The operator sends `y` to `‖y‖² x`.
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hle : ‖y‖ ^ 2 * ‖x‖ ≤ ‖rankOne 𝕜 x y + rankOne 𝕜 y x‖ * ‖y‖ := by
      simpa [h, inner_self_eq_norm_sq_to_K, norm_smul] using
        (rankOne 𝕜 x y + rankOne 𝕜 y x).le_opNorm y
    exact le_of_mul_le_mul_right (by linear_combination hle) (norm_pos_iff.2 hy)

open scoped InnerProductSpace in
/-- For $`a \bot v`, the symmetrized rank-one operator divided by $`\|v\|^2`,
$`\xi \mapsto \|v\|^{-2} (\langle v, \xi\rangle a + \langle a, \xi\rangle v)`, has operator norm
$`\|a\| / \|v\|`. -/
theorem norm_inv_norm_sq_smul_rankOne_add_rankOne {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {a v : E} (h : ⟪a, v⟫_𝕜 = 0) :
    ‖((‖v‖ : 𝕜) ^ 2)⁻¹ • (rankOne 𝕜 a v + rankOne 𝕜 v a)‖ = ‖a‖ / ‖v‖ := by
  rw [norm_smul, norm_rankOne_add_rankOne_of_inner_eq_zero h, norm_inv, norm_pow,
    RCLike.norm_ofReal, abs_norm]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  field_simp

end InnerProductSpace

namespace TauCeti

open InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every normalized rank-one operator {lean}`TauCeti.rankOneDivNormSq 𝕜 y x` is compact. -/
theorem isCompactOperator_rankOneDivNormSq (y : F) (x : E) :
    IsCompactOperator (rankOneDivNormSq 𝕜 y x) := by
  rw [rankOneDivNormSq_def]
  exact (isCompactOperator_rankOne y x).smul _

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {𝕜 𝕜' E F : Type*} [RCLike 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' E] [NormedSpace 𝕜' F]

/-- Normalizing the output of a linear map over an independent scalar field preserves its action,
including at zero. The resulting operator is linear over {lean}`𝕜`. -/
@[simp]
theorem rankOneDivNormSq_apply_map (C : E →L[𝕜'] F) (x : E) :
    rankOneDivNormSq 𝕜 (C x) x x = C x := by
  by_cases hx : x = 0
  · simp [hx]
  exact rankOneDivNormSq_apply_self _ hx

/-- The linear operator matching a linear map on a chosen vector has no larger norm. -/
theorem norm_rankOneDivNormSq_map_le (C : E →L[𝕜'] F) (x : E) :
    ‖rankOneDivNormSq 𝕜 (C x) x‖ ≤ ‖C‖ := by
  rw [norm_rankOneDivNormSq]
  exact C.ratio_le_opNorm x

end ContinuousLinearMap

namespace TauCeti

open InnerProductSpace

/-- Sandwiching a continuous linear map {lean}`T` with {lean}`T x ≠ 0` between
{lean}`rankOneDivNormSq 𝕜 u (T x)` and {lean}`InnerProductSpace.rankOne 𝕜 x v` produces
{lean}`InnerProductSpace.rankOne 𝕜 u v`. -/
theorem rankOneDivNormSq_comp_comp_rankOne {𝕜 E₁ E₂ E₃ E₄ : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    [NormedAddCommGroup E₄] [NormedSpace 𝕜 E₄]
    {T : E₂ →L[𝕜] E₃} {x : E₂} (hx : T x ≠ 0) (u : E₄) (v : E₁) :
    (rankOneDivNormSq 𝕜 u (T x)).comp (T.comp (InnerProductSpace.rankOne 𝕜 x v)) =
      InnerProductSpace.rankOne 𝕜 u v := by
  ext w
  simp [map_smul, rankOneDivNormSq_apply_self u hx]

/-- Multiplication form of {name}`rankOneDivNormSq_comp_comp_rankOne` for endomorphisms of an inner
product space {lean}`H`. -/
theorem rankOneDivNormSq_mul_mul_rankOne {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {T : H →L[𝕜] H} {x : H} (hx : T x ≠ 0) (u v : H) :
    rankOneDivNormSq 𝕜 u (T x) * T * InnerProductSpace.rankOne 𝕜 x v =
      InnerProductSpace.rankOne 𝕜 u v := by
  simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
    rankOneDivNormSq_comp_comp_rankOne hx u v

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric operator $`u \mapsto \langle a, u\rangle b + \langle b, u\rangle a` carries
{lean}`a` to a vector pairing positively with {lean}`b`, for nonzero {lean}`a` and {lean}`b`: the
pairing is $`\|a\|^2 \|b\|^2 + \langle a, b\rangle^2`. -/
theorem inner_rankOne_add_rankOne_apply_pos {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < ⟪(rankOne ℝ b a + rankOne ℝ a b) a, b⟫ := by
  simp only [add_apply, rankOne_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm a b]
  have := mul_pos (pow_pos (norm_pos_iff.2 ha) 2) (pow_pos (norm_pos_iff.2 hb) 2)
  nlinarith [sq_nonneg ⟪b, a⟫]

end TauCeti

namespace TauCeti

open InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The operator $`u \mapsto \sum_j \langle g_j, u\rangle f_j` has norm at most
$`\sum_j \|f_j\| \|g_j\|`. -/
theorem norm_sum_rankOne_le (f : ι → E) (g : ι → F) :
    ‖∑ j, rankOne 𝕜 (f j) (g j)‖ ≤ ∑ j, ‖f j‖ * ‖g j‖ :=
  (norm_sum_le _ _).trans_eq (by simp)

/-- The operator $`u \mapsto \sum_j \langle g_j, u\rangle f_j` takes values in the span of the
$`f_j`. -/
theorem range_sum_rankOne_le (f : ι → E) (g : ι → F) :
    LinearMap.range ((∑ j, rankOne 𝕜 (f j) (g j) : F →L[𝕜] E) : F →ₗ[𝕜] E) ≤
      Submodule.span 𝕜 (Set.range f) := by
  rintro _ ⟨u, rfl⟩
  simpa using Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (inner 𝕜 (g j) u) (Submodule.subset_span (Set.mem_range_self j))

/-- The operator $`u \mapsto \sum_j \langle g_j, u\rangle f_j` has finite rank. -/
theorem hasFiniteRange_sum_rankOne (f : ι → E) (g : ι → F) :
    LinearMap.HasFiniteRange ((∑ j, rankOne 𝕜 (f j) (g j) : F →L[𝕜] E) : F →ₗ[𝕜] E) :=
  (Submodule.fg_span (Set.finite_range f)).of_le (range_sum_rankOne_le f g)

end TauCeti
