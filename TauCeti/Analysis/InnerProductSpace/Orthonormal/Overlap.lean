/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.SpanProjection
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The overlap operator of two finite families and their principal cosines

For finite families $`u : \iota \to E` and $`v : \kappa \to E` in an inner product space, the
_overlap operator_ {name}`TauCeti.overlapOperator` (defined with the frame operators in
{module}`TauCeti.Analysis.InnerProductSpace.Frame.Basic`) is analysis by $`u` after synthesis by
$`v`,

{forward_lean}`EuclideanSpace 𝕜 κ → EuclideanSpace 𝕜 ι`,
$`a \mapsto (\langle u_i, \sum_j a_j v_j\rangle)_i`,

whose matrix in the standard coordinates is $`(\langle u_i, v_j\rangle)_{ij}`. When $`E` is
finite-dimensional it is $`S_u^\dagger S_v` for the synthesis maps $`S_u`, $`S_v`; for orthonormal
families these are the coordinate isometries {name}`Orthonormal.synthesisMapIsometry`, and the
overlap operator records the relative position of the two spanned subspaces in coordinates. On the
diagonal it is the Gram operator.

For orthonormal families the singular values of the overlap operator are the _principal cosines_
$`\cos \theta_0 \ge \cos \theta_1 \ge \cdots` of the two spans (Björck–Golub): writing $`S_u`,
$`S_v` for the coordinate isometries, the cosine map of the spans $`U` and $`V` is
$`P_V P_U = S_v (S_v^\dagger S_u) S_u^\dagger`, and the outer isometric factors do not change
singular values. So these family-level cosines are the subspace-level
{name}`Submodule.principalCosines` of $`U` and $`V`; for two unit vectors the single principal
cosine of the lines they span is $`\|\langle u, v\rangle\|`. Defining them as singular values makes
nonnegativity, ordering and symmetry instances of the singular-value API rather than separate
arguments; the bound $`\cos \theta_k \le 1` comes from the overlap operator being a contraction. The
sum of their squares is the squared Frobenius norm $`\sum_j \sum_i \|\langle u_i, v_j\rangle\|^2` of
the overlap matrix, which gives the _squared Frobenius sine_
$`\sin^2_F \Theta = \sum_k (1 - \cos^2 \theta_k)` of two families of the same size as
$`d - \sum_j \sum_i \|\langle u_i, v_j\rangle\|^2`. Equivalently,
$`\sin^2_F \Theta = \sum_j \|P_{U^\perp} v_j\|^2` is the total squared distance of the $`v_j` from
the span $`U` of the $`u_i`. When the $`u_i` are the members of an orthonormal basis $`(b_k)`
indexed by a coordinate block $`s`, $`P_{U^\perp}` is the projection onto the span of the
complementary block, which gives the cross-block form
$`\sin^2_F \Theta = \sum_j \sum_{k \notin s} \|\langle b_k, v_j\rangle\|^2`. For two eigenbases of
symmetric operators and a common index block, this expresses the Frobenius sine between
corresponding eigenspaces through the overlaps of eigenvectors across the blocks.

The overlap operator and its Frobenius identity make sense for arbitrary finite families; the
principal cosines and the squared Frobenius sine are defined only for orthonormal families.

## Main declarations

* {forward}`TauCeti.norm_overlapOperator_apply_le`: for orthonormal families it is a contraction.
* {forward}`TauCeti.sum_sq_singularValues_overlapOperator`:
  $`\sum_k \sigma_k^2 = \sum_j \sum_i \|\langle u_i, v_j\rangle\|^2`.
* {forward}`TauCeti.cosPrincipalAngles`: the principal cosines of two orthonormal families, as
  singular values of the overlap operator, with
  {forward (full := TauCeti.cosPrincipalAngles_nonneg)}`cosPrincipalAngles_nonneg`,
  {forward (full := TauCeti.cosPrincipalAngles_le_one)}`cosPrincipalAngles_le_one`,
  {forward (full := TauCeti.cosPrincipalAngles_antitone)}`cosPrincipalAngles_antitone` and
  {forward (full := TauCeti.cosPrincipalAngles_comm)}`cosPrincipalAngles_comm`.
* {forward}`Orthonormal.principalCosines_eq_cosPrincipalAngles`: the principal cosines of the spans
  of two orthonormal families are the principal cosines of the families.
* {forward}`Submodule.principalCosines_span_singleton`: for unit vectors $`u` and $`v`, the
  principal cosines of $`\mathbb{k} \cdot u` and $`\mathbb{k} \cdot v` are
  $`\|\langle u, v\rangle\|` followed by zeros.
* {forward}`TauCeti.sinThetaSq`: the squared Frobenius sine of two orthonormal families, with
  {forward}`TauCeti.sinThetaSq_eq_card_sub_sum_norm_inner_sq` and
  {forward}`TauCeti.sinThetaSq_self`.
* {forward}`TauCeti.sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq`:
  $`\sin^2_F \Theta = \sum_j \|P_{U^\perp} v_j\|^2`.
* {forward}`Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal`: for arbitrary finite
  orthonormal families the squared subspace Frobenius sine equals {forward}`TauCeti.sinThetaSq`.
* {forward}`OrthonormalBasis.sq_sinThetaFrobenius_spanIndices`: the cross-overlap formula for
  independently indexed orthonormal-basis blocks.
* {forward}`TauCeti.sinThetaSq_comp_subtypeVal_eq_sum_compl_norm_inner_sq` and
  {forward}`TauCeti.sinThetaSq_comp_subtypeVal_comp_subtypeVal_eq_sum_compl_norm_inner_sq`: the
  cross-block form of the squared Frobenius sine for coordinate blocks of orthonormal bases.

## Provenance

The cross-block Frobenius sine identity is adapted from the AIQ-Kitware DKPS
formalization (Kitware, Inc.; Apache-2.0) and the canonical eigenblock bridge.
The remaining overlap identities are TauCeti developments.

## References

* Å. Björck and G. H. Golub, _Numerical methods for computing angles between linear subspaces_,
  Math. Comp. 27 (1973), 579–594.
* G. H. Golub and C. F. Van Loan, _Matrix Computations_, fourth edition, Johns Hopkins University
  Press, 2013, Section 6.4.3.
* Y. Yu, T. Wang and R. J. Samworth, *A useful variant of the Davis–Kahan theorem for
  statisticians*, Biometrika 102 (2015), 315–323.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  [Fintype κ]

/-! ### Contraction and Frobenius identity -/

/-- The overlap operator of two orthonormal families is a contraction. -/
theorem norm_overlapOperator_apply_le {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) (a : EuclideanSpace 𝕜 κ) :
    ‖overlapOperator 𝕜 u v a‖ ≤ ‖a‖ := by
  rw [overlapOperator_def, LinearMap.comp_apply]
  refine (hu.norm_analysisMap_le _).trans_eq ?_
  rw [← hv.synthesisMapIsometry_toLinearMap, LinearIsometry.coe_toLinearMap,
    LinearIsometry.norm_map]

/-- *Frobenius identity for the overlap operator*: the squared singular values of the overlap
operator sum to the squared Frobenius norm $`\sum_j \sum_i \|\langle u_i, v_j\rangle\|^2` of its
matrix. -/
theorem sum_sq_singularValues_overlapOperator (u : ι → E) (v : κ → E) :
    ((overlapOperator 𝕜 u v).singularValues.sum fun _ s ↦ s ^ 2) =
      ∑ j, ∑ i, ‖⟪u i, v j⟫_𝕜‖ ^ 2 := by
  classical
  set A := overlapOperator 𝕜 u v
  have h : ((A.singularValues.sum fun _ s ↦ s ^ 2 : ℝ) : 𝕜) =
      ((∑ j, ‖A (EuclideanSpace.basisFun κ 𝕜 j)‖ ^ 2 : ℝ) : 𝕜) :=
    A.trace_adjoint_comp_self_eq_sum_sq_singularValues.symm.trans
      (A.trace_adjoint_comp_self_eq_sum_norm_apply_sq _)
  rw [RCLike.ofReal_inj.mp h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, overlapOperator_single, one_smul, norm_analysisMap_sq]

/-! ### Principal cosines -/

/-- The principal cosines of orthonormal finite families {lean}`u` and {lean}`v`: the singular
values of their overlap operator, in nonincreasing order and padded by zeros. These are the cosines
of the principal angles between the two spans. For arbitrary families, the singular values of the
overlap operator are {lean}`(overlapOperator 𝕜 u v).singularValues`. -/
noncomputable def cosPrincipalAngles {u : ι → E} {v : κ → E} (_hu : Orthonormal 𝕜 u)
    (_hv : Orthonormal 𝕜 v) : ℕ →₀ ℝ :=
  (overlapOperator 𝕜 u v).singularValues

theorem cosPrincipalAngles_def {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) :
    cosPrincipalAngles hu hv = (overlapOperator 𝕜 u v).singularValues :=
  (rfl)

/-- The principal cosines are nonnegative. -/
theorem cosPrincipalAngles_nonneg {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) (k : ℕ) : 0 ≤ cosPrincipalAngles hu hv k :=
  LinearMap.singularValues_nonneg _ k

/-- The principal cosines form a nonincreasing sequence
$`\cos \theta_0 \ge \cos \theta_1 \ge \cdots`. -/
theorem cosPrincipalAngles_antitone {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) : Antitone (cosPrincipalAngles hu hv) :=
  LinearMap.singularValues_antitone _

/-- Swapping the two families leaves the principal cosines unchanged. -/
theorem cosPrincipalAngles_comm {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) : cosPrincipalAngles hu hv = cosPrincipalAngles hv hu := by
  rw [cosPrincipalAngles_def, cosPrincipalAngles_def, ← adjoint_overlapOperator,
    LinearMap.singularValues_adjoint]

/-- There are at most as many nonzero principal cosines as members of the second family. -/
theorem cosPrincipalAngles_of_card_le_right {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) {k : ℕ} (hk : Fintype.card κ ≤ k) : cosPrincipalAngles hu hv k = 0 :=
  LinearMap.singularValues_of_finrank_le _ (by rwa [finrank_euclideanSpace])

/-- There are at most as many nonzero principal cosines as members of the first family. -/
theorem cosPrincipalAngles_of_card_le_left {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) {k : ℕ} (hk : Fintype.card ι ≤ k) : cosPrincipalAngles hu hv k = 0 := by
  rw [cosPrincipalAngles_comm, cosPrincipalAngles_of_card_le_right hv hu hk]

/-- The principal cosines are at most $`1`. -/
theorem cosPrincipalAngles_le_one {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) (k : ℕ) : cosPrincipalAngles hu hv k ≤ 1 := by
  set A := overlapOperator 𝕜 u v
  rcases lt_or_ge k (finrank 𝕜 (EuclideanSpace 𝕜 κ)) with hk | hk
  · -- `σₖ = ‖A wₖ‖` for the `k`-th right singular vector `wₖ`, a unit vector.
    have h := A.norm_apply_rightSingularBasis ⟨k, hk⟩
    rw [Fin.val_mk] at h
    rw [cosPrincipalAngles_def, ← h]
    exact (norm_overlapOperator_apply_le hu hv _).trans_eq (A.rightSingularBasis.norm_eq_one _)
  · rw [cosPrincipalAngles_def, A.singularValues_of_finrank_le hk]
    exact zero_le_one

/-- The squared principal cosines are at most $`1`, so each term $`1 - \cos^2 \theta_k` of the
squared Frobenius sine is nonnegative. -/
theorem sq_cosPrincipalAngles_le_one {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) (k : ℕ) : cosPrincipalAngles hu hv k ^ 2 ≤ 1 :=
  pow_le_one₀ (cosPrincipalAngles_nonneg hu hv k) (cosPrincipalAngles_le_one hu hv k)

/-- The squares of the principal cosines sum to the squared Frobenius norm
$`\sum_j \sum_i \|\langle u_i, v_j\rangle\|^2` of the overlap matrix. -/
theorem sum_range_sq_cosPrincipalAngles {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) :
    ∑ k ∈ Finset.range (Fintype.card κ), cosPrincipalAngles hu hv k ^ 2 =
      ∑ j, ∑ i, ‖⟪u i, v j⟫_𝕜‖ ^ 2 := by
  rw [← sum_sq_singularValues_overlapOperator, ← cosPrincipalAngles_def hu hv,
    Finsupp.sum_of_support_subset _ (fun k hk ↦ Finset.mem_range.mpr ?_) _ fun _ _ ↦ by simp]
  by_contra h
  exact Finsupp.mem_support_iff.mp hk (cosPrincipalAngles_of_card_le_right hu hv (not_lt.mp h))

/-- The sum of the first {lean}`n` principal cosines is the {lean}`n`-th Ky Fan sum of the overlap
operator. -/
theorem sum_range_cosPrincipalAngles_eq_kyFanSum {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) (n : ℕ) :
    ∑ k ∈ Finset.range n, cosPrincipalAngles hu hv k = (overlapOperator 𝕜 u v).kyFanSum n := by
  rw [LinearMap.kyFanSum_def, cosPrincipalAngles_def]

/-! ### The squared Frobenius sine -/

/-- The squared Frobenius sine $`\sin^2_F \Theta = \sum_k (1 - \cos^2 \theta_k)` between the spans
of two orthonormal families of the same size $`d`, summed over their first $`d` principal cosines.
-/
noncomputable def sinThetaSq {u v : ι → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card ι), (1 - cosPrincipalAngles hu hv k ^ 2)

theorem sinThetaSq_def {u v : ι → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    sinThetaSq hu hv =
      ∑ k ∈ Finset.range (Fintype.card ι), (1 - cosPrincipalAngles hu hv k ^ 2) :=
  (rfl)

/-- For orthonormal families of size $`d`, $`\sin^2_F \Theta = d - \sum_k \cos^2 \theta_k`. -/
theorem sinThetaSq_eq_card_sub_sum_sq {u v : ι → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) :
    sinThetaSq hu hv =
      Fintype.card ι - ∑ k ∈ Finset.range (Fintype.card ι), cosPrincipalAngles hu hv k ^ 2 := by
  simp [sinThetaSq_def, Finset.sum_sub_distrib]

/-- For orthonormal families of size $`d`,
$`\sin^2_F \Theta = d - \sum_j \sum_i \|\langle u_i, v_j\rangle\|^2`, the size minus the squared
Frobenius norm of the overlap matrix: the squared Frobenius sine between the spans, computed
directly from the inner products. -/
theorem sinThetaSq_eq_card_sub_sum_norm_inner_sq {u v : ι → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) : sinThetaSq hu hv = Fintype.card ι - ∑ j, ∑ i, ‖⟪u i, v j⟫_𝕜‖ ^ 2 := by
  rw [sinThetaSq_eq_card_sub_sum_sq, sum_range_sq_cosPrincipalAngles]

/-- Swapping the two families leaves the squared Frobenius sine unchanged. -/
theorem sinThetaSq_comm {u v : ι → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    sinThetaSq hu hv = sinThetaSq hv hu := by
  rw [sinThetaSq_def, sinThetaSq_def, cosPrincipalAngles_comm]

/-- The squared Frobenius sine is nonnegative. -/
theorem sinThetaSq_nonneg {u v : ι → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    0 ≤ sinThetaSq hu hv :=
  Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (sq_cosPrincipalAngles_le_one hu hv k)

/-- An orthonormal family makes no angle with itself: its squared Frobenius sine vanishes. -/
@[simp]
theorem sinThetaSq_self {v : ι → E} (hv : Orthonormal 𝕜 v) : sinThetaSq hv hv = 0 := by
  classical
  rw [sinThetaSq_eq_card_sub_sum_norm_inner_sq, sub_eq_zero]
  simp [orthonormal_iff_ite.mp hv, apply_ite]

/-- All $`d` principal cosines of an orthonormal family of size $`d` with itself equal $`1`. -/
theorem cosPrincipalAngles_self_of_lt {v : ι → E} (hv : Orthonormal 𝕜 v) {k : ℕ}
    (hk : k < Fintype.card ι) : cosPrincipalAngles hv hv k = 1 := by
  -- Every term `1 - cos² θₖ` of the vanishing sum `sin²_F Θ` is nonnegative, so each vanishes.
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sub_nonneg.mpr (sq_cosPrincipalAngles_le_one hv hv k)).mp
      ((sinThetaSq_def hv hv).symm.trans (sinThetaSq_self hv)) k (Finset.mem_range.mpr hk)
  rwa [sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (cosPrincipalAngles_nonneg hv hv k) two_ne_zero] at h

/-! ### The squared Frobenius sine through projections and coordinate blocks -/

/-- The squared Frobenius sine is the total squared distance of the second family from the span
{lean}`U` of the first: $`\sin^2_F \Theta = \sum_j \|P_{U^\perp} v_j\|^2`. -/
theorem sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq {u v : ι → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (hU : Submodule.span 𝕜 (Set.range u) = U) :
    sinThetaSq hu hv = ∑ j, ‖Uᗮ.starProjection (v j)‖ ^ 2 := by
  rw [sinThetaSq_eq_card_sub_sum_norm_inner_sq, ← Finset.card_univ, Finset.card_eq_sum_ones,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- `1 = ‖vⱼ‖² = ‖P_U vⱼ‖² + ‖P_{Uᗮ} vⱼ‖²`, and `‖P_U vⱼ‖² = ∑ᵢ ‖⟪uᵢ, vⱼ⟫‖²`.
  rw [← hu.norm_starProjection_sq_eq_sum hU, Nat.cast_one, ← one_pow 2, ← hv.1 j,
    U.norm_sq_eq_add_norm_sq_starProjection (v j), add_sub_cancel_left]

/-- *Cross-block form of the squared Frobenius sine.* Let $`u` be the members of an orthonormal
basis {lean}`b` indexed by a coordinate block {lean}`s`, and let {lean}`v` be any orthonormal family
indexed by {lean}`s`. Then
$`\sin^2_F \Theta = \sum_j \sum_{k \notin s} \|\langle b_k, v_j\rangle\|^2`: the squared Frobenius
sine is the energy of the $`v_j` in the complementary coordinates. -/
theorem sinThetaSq_comp_subtypeVal_eq_sum_compl_norm_inner_sq [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (s : Finset ι) {v : s → E} (hv : Orthonormal 𝕜 v) :
    sinThetaSq (b.orthonormal.comp _ Subtype.val_injective) hv =
      ∑ j, ∑ k ∈ sᶜ, ‖⟪b k, v j⟫_𝕜‖ ^ 2 := by
  have := Module.Finite.of_basis b.toBasis
  rw [sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq _ hv
    (b.span_range_comp_subtypeVal_eq_spanIndices s)]
  exact Finset.sum_congr rfl fun j _ ↦
    b.norm_starProjection_orthogonal_spanIndices_sq s (v j)

/-- *Eigenblock sine formula.* For two orthonormal bases {lean}`b` and {lean}`c` and a common
coordinate block {lean}`s`, the squared Frobenius sine between the blocks $`(b_i)_{i \in s}` and
$`(c_j)_{j \in s}` is the cross-block sum
$`\sum_{j \in s} \sum_{k \notin s} \|\langle b_k, c_j\rangle\|^2`. Applied to eigenbases of two
symmetric operators, this compares the eigenspaces selected by the same eigenvalue indices.
-/
theorem sinThetaSq_comp_subtypeVal_comp_subtypeVal_eq_sum_compl_norm_inner_sq [DecidableEq ι]
    (b c : OrthonormalBasis ι 𝕜 E) (s : Finset ι) :
    sinThetaSq (b.orthonormal.comp _ Subtype.val_injective)
        (c.orthonormal.comp ((↑) : s → ι) Subtype.val_injective) =
      ∑ j ∈ s, ∑ k ∈ sᶜ, ‖⟪b k, c j⟫_𝕜‖ ^ 2 := by
  rw [sinThetaSq_comp_subtypeVal_eq_sum_compl_norm_inner_sq]
  exact Finset.sum_coe_sort s fun j ↦ ∑ k ∈ sᶜ, ‖⟪b k, c j⟫_𝕜‖ ^ 2

end TauCeti

namespace Submodule

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- The squared Frobenius sine of the spans of equally indexed orthonormal
families is their family-level squared Frobenius sine {name}`TauCeti.sinThetaSq`.
The order reflects the directed projection $`P_{U^\perp} P_V`. -/
theorem sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    {u v : ι → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hU : Submodule.span 𝕜 (Set.range u) = U)
    (hV : Submodule.span 𝕜 (Set.range v) = V) :
    V.sinThetaFrobenius U ^ 2 = TauCeti.sinThetaSq hu hv := by
  calc
    V.sinThetaFrobenius U ^ 2 =
        ∑ j, ‖Uᗮ.starProjection (v j)‖ ^ 2 :=
      V.sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal U hv hV
    _ = TauCeti.sinThetaSq hu hv :=
      (TauCeti.sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq hu hv hU).symm

end Submodule

namespace OrthonormalBasis

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- For independently indexed coordinate blocks of two orthonormal bases, the squared
Frobenius sine is the cross-block overlap sum over the selected vectors of {lean}`b`
and the complementary vectors of {lean}`a`. The two blocks need not have equal cardinality. -/
theorem sq_sinThetaFrobenius_spanIndices (a : OrthonormalBasis ι 𝕜 E)
    (b : OrthonormalBasis κ 𝕜 E) (s : Finset ι) (t : Finset κ) :
    letI : FiniteDimensional 𝕜 E := Module.Finite.of_basis a.toBasis
    (b.spanIndices (↑t : Set κ)).sinThetaFrobenius
        (a.spanIndices (↑s : Set ι)) ^ 2 =
      ∑ j ∈ t, ∑ k ∈ sᶜ, ‖⟪a k, b j⟫_𝕜‖ ^ 2 := by
  classical
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis a.toBasis
  calc
    (b.spanIndices (↑t : Set κ)).sinThetaFrobenius
        (a.spanIndices (↑s : Set ι)) ^ 2 =
      ∑ j ∈ t, ‖(a.spanIndices (↑s : Set ι))ᗮ.starProjection (b j)‖ ^ 2 :=
      b.sq_sinThetaFrobenius_spanIndices_eq_sum_projection t
        (a.spanIndices (↑s : Set ι))
    _ = ∑ j ∈ t, ∑ k ∈ sᶜ, ‖⟪a k, b j⟫_𝕜‖ ^ 2 := by
      exact Finset.sum_congr rfl fun j _ =>
        a.norm_starProjection_orthogonal_spanIndices_sq s (b j)

end OrthonormalBasis

/-! ### Principal cosines of the spans -/

namespace Orthonormal

open TauCeti

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] [Fintype κ]

/-- *Family/subspace cosine bridge.* The principal cosines of the spans {lean}`U` and {lean}`V` of
two finite orthonormal families, the singular values of $`P_V P_U`, are the principal cosines of the
families, the singular values of their overlap operator. -/
theorem principalCosines_eq_cosPrincipalAngles {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (hU : Submodule.span 𝕜 (Set.range u) = U)
    (hV : Submodule.span 𝕜 (Set.range v) = V) :
    U.principalCosines V = cosPrincipalAngles hu hv := by
  -- `P_V P_U = S_v (S_v† S_u) S_u†` for the coordinate isometries `S_u` and `S_v`, and the outer
  -- isometric factors do not change the singular values.
  have h : (U.cosThetaMap V : E →ₗ[𝕜] E) = hv.synthesisMapIsometry.toLinearMap ∘ₗ
      (overlapOperator 𝕜 v u ∘ₗ LinearMap.adjoint hu.synthesisMapIsometry.toLinearMap) := by
    rw [Submodule.cosThetaMap_def, ContinuousLinearMap.toLinearMap_comp,
      hu.toLinearMap_starProjection_eq_frameOperator hU,
      hv.toLinearMap_starProjection_eq_frameOperator hV, frameOperator_def, frameOperator_def,
      synthesisMapIsometry_toLinearMap, synthesisMapIsometry_toLinearMap, adjoint_synthesisMap,
      overlapOperator_def]
    simp only [LinearMap.comp_assoc]
  rw [Submodule.principalCosines_def, h, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry, cosPrincipalAngles_comm hu hv,
    cosPrincipalAngles_def]

end Orthonormal

namespace Submodule

open TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- *One-dimensional cosine formula.* For unit vectors {lean}`u` and {lean}`v`, the only principal
cosine of the lines $`\mathbb{k} \cdot u` and $`\mathbb{k} \cdot v` is $`\|\langle u, v\rangle\|`.
-/
theorem principalCosines_span_singleton {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (𝕜 ∙ u).principalCosines (𝕜 ∙ v) = Finsupp.single 0 ‖⟪u, v⟫_𝕜‖ := by
  have hu' : Orthonormal 𝕜 fun _ : Unit ↦ u := orthonormal_subsingleton_iff.mpr fun _ ↦ hu
  have hv' : Orthonormal 𝕜 fun _ : Unit ↦ v := orthonormal_subsingleton_iff.mpr fun _ ↦ hv
  rw [hu'.principalCosines_eq_cosPrincipalAngles hv' (by rw [Set.range_const])
    (by rw [Set.range_const]), cosPrincipalAngles_def,
    LinearMap.singularValues_eq_single_of_finrank_eq_one _ (by simp)
      (x := EuclideanSpace.single () 1) (by simp)]
  simp [EuclideanSpace.norm_eq]

end Submodule
