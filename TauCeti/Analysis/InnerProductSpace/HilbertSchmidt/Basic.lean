/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Operator.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert–Schmidt energy and the Hilbert–Schmidt norm

For a bounded operator $`T`, a continuous $`\mathbb{k}`-linear map from $`E` to $`F`, between
Hilbert spaces and a Hilbert basis $`(b_i)` of the source, the *Hilbert–Schmidt energy* is the
unconditional sum $`E_b(T) = \sum'_{i} \|T b_i\|_e^2` in $`\mathbb{R}\ge0\infty`. Working in
$`\mathbb{R}\ge0\infty` means that no summability hypothesis is ever needed: an operator that is not
Hilbert–Schmidt simply has energy $`\infty`, and iterated sums may be exchanged freely.

Expanding each column $`T b_i` in a Hilbert basis $`(c_j)` of the target by Parseval writes the
energy as the double sum $`\sum'_{i} \sum'_{j} \|\langle c_j, T b_i \rangle\|_e^2`. Exchanging the
two sums identifies it with the energy of the adjoint, $`E_b(T) = E_c(T^\dagger)`, and applying this
twice shows that $`E_b(T)` does not depend on the basis $`b`. Its square root therefore defines a
basis-free *Hilbert–Schmidt norm* $`\|T\|_{HS}`, which is invariant under taking adjoints and
homogeneous under scalar multiplication. For operators of finite energy it dominates the operator
norm and satisfies the two-sided ideal inequality $`\|A T B\|_{HS} \le \|A\| \|T\|_{HS} \|B\|`; an
operator of infinite energy has $`\|T\|_{HS} = 0`. The square root of the energy satisfies the
triangle inequality, by Minkowski's inequality for unconditional sums in $`\mathbb{R}\ge0\infty`, so
the Hilbert–Schmidt norm is subadditive on operators of finite energy. On a finite-dimensional
source the energy is the square of the Frobenius seminorm
{name}`TauCeti.UnitarilyInvariantSeminorm.frobenius`.

These are the norm estimates behind the Hilbert–Schmidt class of operators: its identification with
$`\mathcal{l}^2` families of columns, and the compactness of Hilbert–Schmidt operators.

## Main definitions

* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy` of $`T` and $`b`: the energy
  $`\sum'_{i} \|T b_i\|_e^2` in $`\mathbb{R}\ge0\infty`.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm` of $`T`: the Hilbert–Schmidt norm
  $`\sqrt{\operatorname{toReal}(E_b(T))}`, computed in any Hilbert basis $`b` of the source.

## Main results

* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum`: the Parseval expansion
  $`E_b(T) = \sum'_{i} \sum'_{j} \|\langle c_j, T b_i \rangle\|_e^2`.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_adjoint`: $`E_c(T^\dagger) = E_b(T)`.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_indep`: the energy is independent of the basis.
* {forward}`ContinuousLinearMap.enorm_sq_le_hilbertSchmidtEnergy`: $`\|T\|_e^2 \le E_b(T)`.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_left` and
  {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right`: one-sided ideal bounds for the
  energy.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_comp_comp_le`:
  $`E(A T B) \le \|A\|_e^2 E(T) \|B\|_e^2`.
* {forward}`ContinuousLinearMap.rpow_hilbertSchmidtEnergy_add_le`: the triangle inequality
  $`E_b(S + T)^{1/2} \le E_b(S)^{1/2} + E_b(T)^{1/2}`.
* {forward}`ContinuousLinearMap.tsum_enorm_apply_mul_enorm_apply_le`: Cauchy–Schwarz for two
  operators on a common source, $`\sum_i \|A c_i\| \|B c_i\| \le E_c(A)^{1/2} E_c(B)^{1/2}`.
* {forward}`ContinuousLinearMap.hasSum_sq_norm_apply`: for an operator of finite energy,
  $`\sum_i \|T b_i\|^2 = \|T\|_{HS}^2` as a real {name}`HasSum`.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_smul` and
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_smul`: homogeneity,
  $`E_b(c \bullet T) = \|c\|_e^2 E_b(T)` and $`\|c \bullet T\|_{HS} = \|c\| \|T\|_{HS}`.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_rankOne` and
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_rankOne`: the rank-one operator
  $`\operatorname{rankOne}(\mathbb{k}, x, y) = \langle y, \cdot \rangle \bullet x` (see
  {name}`InnerProductSpace.rankOne`) has energy $`\|x\|_e^2 \|y\|_e^2` and Hilbert–Schmidt norm
  $`\|x\| \|y\|`.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_id` and
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_id`: the identity has energy $`\#\iota` in a
  Hilbert basis indexed by $`\iota`, and in finite dimension Hilbert–Schmidt norm
  $`\sqrt{\operatorname{finrank}(\mathbb{k}, E)}`.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm_adjoint`: $`\|T^\dagger\|_{HS} = \|T\|_{HS}`, for
  every operator.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm_add_le`:
  $`\|S + T\|_{HS} \le \|S\|_{HS} + \|T\|_{HS}` when $`S` has finite energy.
* {forward}`ContinuousLinearMap.norm_le_hilbertSchmidtNorm` and
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le`: domination of the operator norm
  and the two-sided ideal inequality for the Hilbert–Schmidt norm of a finite-energy operator.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm_comp_le_left` and
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_comp_le_right`: the one-sided ideal inequalities
  $`\|A T\|_{HS} \le \|A\| \|T\|_{HS}` and $`\|T B\|_{HS} \le \|T\|_{HS} \|B\|` for a finite-energy
  operator $`T`.
* {forward}`ContinuousLinearMap.sum_norm_apply_le_sqrt_card_mul_hilbertSchmidtNorm`: for a finite
  orthonormal family $`v` indexed by $`\kappa`,
  $`\sum_i \|T(v(i))\| \le \sqrt{\operatorname{card}(\kappa)}\, \|T\|_{HS}` when $`T` has finite
  energy.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius`: on a
  finite-dimensional source, $`E_b(T) = \|T\|_F^2`.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm_eq_frobenius` and
  {forward}`ContinuousLinearMap.continuous_hilbertSchmidtNorm`: on a finite-dimensional source,
  $`\|T\|_{HS} = \|T\|_F`, and the Hilbert–Schmidt norm is continuous for the operator norm.
* {forward}`ContinuousLinearMap.sq_hilbertSchmidtNorm_sub_adjoint`: for an operator $`A` on a
  finite-dimensional space,
  $`\|A - A^\dagger\|_{HS}^2 = 2 \|A\|_{HS}^2 - 2 \operatorname{Re} \operatorname{tr}(A^2)`.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_ne_top`: an operator with a finite-dimensional
  source has finite energy.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm_add_le_of_finiteDimensional`,
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_comp_le_left_of_finiteDimensional` and
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_comp_le_right_of_finiteDimensional`: the triangle
  and one-sided ideal inequalities with no finiteness hypothesis, on a finite-dimensional source.
* {forward}`ContinuousLinearMap.sq_hilbertSchmidtNorm_le_finrank_mul_sq_norm`: on a
  finite-dimensional source, $`\|T\|_{HS}^2 \le d \|T\|^2` with $`d` the dimension of the source.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  edition, Academic Press, 1980, Section VI.6.
* B. Simon, _Trace Ideals and Their Applications_, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Section 2.
-/

public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F G H ι ι' κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The *Hilbert–Schmidt energy* $`E_b(T) = \sum'_{i} \|T b_i\|_e^2` of a bounded operator {lean}`T`
relative to a Hilbert basis $`(b_i)` of its source. It takes values in $`\mathbb{R}\ge0\infty`, and
is finite exactly for the Hilbert–Schmidt operators. It does not depend on {lean}`b`, see
{forward}`hilbertSchmidtEnergy_indep`. -/
noncomputable def hilbertSchmidtEnergy (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) : ℝ≥0∞ :=
  ∑' i, ‖T (b i)‖ₑ ^ 2

theorem hilbertSchmidtEnergy_def (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtEnergy b = ∑' i, ‖T (b i)‖ₑ ^ 2 :=
  (rfl)

/-- *Parseval expansion of the Hilbert–Schmidt energy.* Expanding each column $`T b_i` in a Hilbert
basis $`(c_j)` of the target gives
$`E_b(T) = \sum'_{i} \sum'_{j} \|\langle c_j, T b_i \rangle\|_e^2`. -/
theorem hilbertSchmidtEnergy_eq_tsum_tsum (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) :
    T.hilbertSchmidtEnergy b = ∑' i, ∑' j, ‖⟪c j, T (b i)⟫_𝕜‖ₑ ^ 2 := by
  simp only [hilbertSchmidtEnergy_def, c.tsum_eNorm_inner_sq]

@[simp]
theorem hilbertSchmidtEnergy_zero (b : HilbertBasis ι 𝕜 E) :
    (0 : E →L[𝕜] F).hilbertSchmidtEnergy b = 0 := by
  simp [hilbertSchmidtEnergy_def]

/-- The energy is homogeneous of degree two: $`E_b(c \bullet T) = \|c\|_e^2 E_b(T)`. -/
@[simp]
theorem hilbertSchmidtEnergy_smul (c : 𝕜) (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (c • T).hilbertSchmidtEnergy b = ‖c‖ₑ ^ 2 * T.hilbertSchmidtEnergy b := by
  simp [hilbertSchmidtEnergy_def, eNorm_smul, mul_pow, ENNReal.tsum_mul_left]

/-- Negating an operator preserves its Hilbert–Schmidt energy in any Hilbert basis. -/
@[simp]
theorem hilbertSchmidtEnergy_neg (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (-T).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b := by
  rw [← neg_one_smul 𝕜 T]
  simp only [hilbertSchmidtEnergy_smul, eNorm_neg, eNorm_one, one_pow, one_mul]

/-- *Rank-one operators.* The Hilbert–Schmidt energy of
$`\operatorname{rankOne}(\mathbb{k}, x, y) = \langle y, \cdot \rangle \bullet x` is
$`\|x\|_e^2 \|y\|_e^2` in every Hilbert basis of the source. -/
@[simp]
theorem hilbertSchmidtEnergy_rankOne (x : F) (y : E) (b : HilbertBasis ι 𝕜 E) :
    (InnerProductSpace.rankOne 𝕜 x y).hilbertSchmidtEnergy b = ‖x‖ₑ ^ 2 * ‖y‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_def, ← b.tsum_eNorm_inner_sq y, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [InnerProductSpace.rankOne_apply, eNorm_smul, mul_pow, mul_comm, ← ofReal_norm ⟪y, b i⟫_𝕜,
    norm_inner_symm, ofReal_norm]

/-- The Hilbert–Schmidt energy of the identity is the cardinality of the Hilbert basis. -/
@[simp]
theorem hilbertSchmidtEnergy_id (b : HilbertBasis ι 𝕜 E) :
    (ContinuousLinearMap.id 𝕜 E).hilbertSchmidtEnergy b = ENat.card ι := by
  have h1 (i : ι) : ‖b i‖ₑ = 1 := by rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one]
  simp [hilbertSchmidtEnergy_def, h1]

/-- Composition on the left with a bounded operator scales the energy by at most $`\|A\|_e^2`. -/
theorem hilbertSchmidtEnergy_comp_le_left (A : F →L[𝕜] G) (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    (A ∘L T).hilbertSchmidtEnergy b ≤ ‖A‖ₑ ^ 2 * T.hilbertSchmidtEnergy b := by
  rw [hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def, ← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun i ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le (A.le_opENorm _) 2

/-- *Triangle inequality for the Hilbert–Schmidt energy.* The square root of the energy is
subadditive: $`E_b(S + T)^{1/2} \le E_b(S)^{1/2} + E_b(T)^{1/2}`, with no finiteness assumption. -/
theorem rpow_hilbertSchmidtEnergy_add_le (S T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (S + T).hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≤
      S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) + T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) := by
  have h := ENNReal.Lp_add_le_tsum (fun i ↦ ‖S (b i)‖ₑ) (fun i ↦ ‖T (b i)‖ₑ) one_le_two
  simp only [ENNReal.rpow_two] at h
  refine le_trans ?_ h
  gcongr
  exact _root_.tsum_le_tsum fun i ↦ by gcongr; exact eNorm_add_le _ _

/-- *Cauchy–Schwarz for Hilbert–Schmidt columns.* For operators {lean}`A`, {lean}`B` on a common
source and a Hilbert basis $`(c_i)` of it,
$`\sum_i \|A c_i\| \|B c_i\| \le E_c(A)^{1/2} E_c(B)^{1/2}` in $`\mathbb{R}\ge0\infty`. -/
theorem tsum_enorm_apply_mul_enorm_apply_le (A : E →L[𝕜] F) (B : E →L[𝕜] G)
    (c : HilbertBasis ι 𝕜 E) :
    ∑' i, ‖A (c i)‖ₑ * ‖B (c i)‖ₑ ≤
      A.hilbertSchmidtEnergy c ^ (1 / 2 : ℝ) * B.hilbertSchmidtEnergy c ^ (1 / 2 : ℝ) := by
  simpa [hilbertSchmidtEnergy_def, ENNReal.rpow_two] using
    ENNReal.inner_le_Lp_mul_Lq_tsum (fun i ↦ ‖A (c i)‖ₑ) (fun i ↦ ‖B (c i)‖ₑ)
      Real.HolderConjugate.two_two

/-- For operators {lean}`A`, {lean}`B` of finite Hilbert–Schmidt energy on a common source, the
products $`\|A c_i\| \|B c_i\|` along a Hilbert basis are summable. -/
theorem summable_norm_apply_mul_norm_apply (A : E →L[𝕜] F) (B : E →L[𝕜] G) (c : HilbertBasis ι 𝕜 E)
    (hA : A.hilbertSchmidtEnergy c ≠ ∞) (hB : B.hilbertSchmidtEnergy c ≠ ∞) :
    Summable fun i ↦ ‖A (c i)‖ * ‖B (c i)‖ := by
  have hne : ∑' i, ‖A (c i)‖ₑ * ‖B (c i)‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp [hA]) (by simp [hB]))
      (tsum_enorm_apply_mul_enorm_apply_le A B c)
  simpa using ENNReal.summable_toReal hne

/-- Embedding the target into its completion does not change the energy. -/
@[simp]
theorem hilbertSchmidtEnergy_toComplL_comp (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    ((UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L
      T).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b := by
  simp [hilbertSchmidtEnergy_def]

section AdjointEnergy

variable [CompleteSpace E] [CompleteSpace F]

/-- *Adjoint energy swap.* For Hilbert bases $`(b_i)` of the source and $`(c_j)` of the target, the
energy of {lean}`adjoint T` relative to {lean}`c` equals the energy of {lean}`T` relative to
{lean}`b`: both are the double sum $`\sum \|\langle c_j, T b_i \rangle\|_e^2`, summed in the two
possible orders. -/
theorem hilbertSchmidtEnergy_adjoint (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) :
    (adjoint T).hilbertSchmidtEnergy c = T.hilbertSchmidtEnergy b := by
  rw [hilbertSchmidtEnergy_eq_tsum_tsum _ c b, hilbertSchmidtEnergy_eq_tsum_tsum _ b c,
    _root_.tsum_comm]
  simp_rw [adjoint_inner_right, ← ofReal_norm, norm_inner_symm]

end AdjointEnergy

/-- *Basis independence of the Hilbert–Schmidt energy.* Any two Hilbert bases of the source give
the same energy. The target need not be complete. -/
theorem hilbertSchmidtEnergy_indep (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (b' : HilbertBasis ι' 𝕜 E) :
    T.hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b' := by
  have := b.completeSpace
  -- Replace the target by its completion, which is complete.
  rw [← hilbertSchmidtEnergy_toComplL_comp T b, ← hilbertSchmidtEnergy_toComplL_comp T b']
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion F)
  rw [← hilbertSchmidtEnergy_adjoint _ b c, hilbertSchmidtEnergy_adjoint _ b' c]

/-- Composition on the right with a bounded operator scales the energy by at most $`\|B\|_e^2`. The
two energies may be computed in Hilbert bases of different spaces. -/
theorem hilbertSchmidtEnergy_comp_le_right (T : F →L[𝕜] G) (B : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F) :
    (T ∘L B).hilbertSchmidtEnergy b ≤ T.hilbertSchmidtEnergy c * ‖B‖ₑ ^ 2 := by
  have := b.completeSpace
  have := c.completeSpace
  rw [← hilbertSchmidtEnergy_toComplL_comp (T ∘L B) b, ← hilbertSchmidtEnergy_toComplL_comp T c,
    ← comp_assoc]
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion G)
  rw [← hilbertSchmidtEnergy_adjoint _ b d, ← hilbertSchmidtEnergy_adjoint _ c d, adjoint_comp,
    mul_comm, ← LinearIsometryEquiv.eNorm_map adjoint B]
  exact hilbertSchmidtEnergy_comp_le_left _ _ d

/-- *Two-sided ideal inequality for the energy.* $`E_b(A T B) \le \|A\|_e^2 E_c(T) \|B\|_e^2`, where
{lean}`b` and {lean}`c` are Hilbert bases of the sources of {lean}`B` and {lean}`T`. -/
theorem hilbertSchmidtEnergy_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F) :
    (A ∘L T ∘L B).hilbertSchmidtEnergy b ≤
      ‖A‖ₑ ^ 2 * T.hilbertSchmidtEnergy c * ‖B‖ₑ ^ 2 := by
  rw [mul_assoc]
  grw [hilbertSchmidtEnergy_comp_le_left A _ b, hilbertSchmidtEnergy_comp_le_right T B b c]

/-- *Hilbert–Schmidt domination of the operator norm*, in energy form: $`\|T\|_e^2 \le E_b(T)`. -/
theorem enorm_sq_le_hilbertSchmidtEnergy (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    ‖T‖ₑ ^ 2 ≤ T.hilbertSchmidtEnergy b := by
  have := b.completeSpace
  rw [← eNorm_toComplL_comp T, ← hilbertSchmidtEnergy_toComplL_comp T b]
  generalize (UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L T = T
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion F)
  -- `‖T x‖ₑ² = ∑' j, ‖⟪T† cⱼ, x⟫‖ₑ² ≤ (∑' j, ‖T† cⱼ‖ₑ²) ‖x‖ₑ² = E_c(T†) ‖x‖ₑ²`.
  have key (x : E) : ‖T x‖ₑ ^ 2 ≤ T.hilbertSchmidtEnergy b * ‖x‖ₑ ^ 2 := by
    rw [← hilbertSchmidtEnergy_adjoint T b c, hilbertSchmidtEnergy_def, ← ENNReal.tsum_mul_right,
      ← c.tsum_eNorm_inner_sq]
    refine _root_.tsum_le_tsum fun j ↦ ?_
    rw [← adjoint_inner_left, ← mul_pow]
    exact pow_le_pow_left₀ zero_le (eNorm_inner_le_eNorm _ _) 2
  set M := T.hilbertSchmidtEnergy b ^ (2⁻¹ : ℝ)
  have hM : M ^ 2 = T.hilbertSchmidtEnergy b := ENNReal.rpow_inv_natCast_pow two_ne_zero _
  rw [← hM]
  refine pow_le_pow_left₀ zero_le (T.opENorm_le_bound fun x ↦ ?_) 2
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, hM]
  exact key x

/-- On a finite-dimensional source, the Hilbert–Schmidt energy is the square of the Frobenius
seminorm {name}`TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
theorem hilbertSchmidtEnergy_eq_ofReal_sq_frobenius [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtEnergy b =
      ENNReal.ofReal (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F T.toLinearMap ^ 2) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  let e := stdOrthonormalBasis 𝕜 E
  rw [hilbertSchmidtEnergy_indep T b e.toHilbertBasis, hilbertSchmidtEnergy_def,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, tsum_fintype]
  simp [e.coe_toHilbertBasis, ENNReal.ofReal_pow]

/-- An operator with a finite-dimensional source has finite Hilbert–Schmidt energy. -/
theorem hilbertSchmidtEnergy_ne_top [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) : T.hilbertSchmidtEnergy b ≠ ∞ := by
  rw [hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
  exact ENNReal.ofReal_ne_top

section Norm

variable [CompleteSpace E]

/-- The *Hilbert–Schmidt norm* $`\|T\|_{HS} = \sqrt{\operatorname{toReal}(E_b(T))}` of a bounded
operator, computed in a Hilbert basis $`b` of the source chosen once and for all; by
{forward}`hilbertSchmidtNorm_eq_sqrt` any Hilbert basis gives the same value. It is meaningful for
operators of finite energy: an operator of infinite energy has Hilbert–Schmidt norm $`0`. -/
noncomputable def hilbertSchmidtNorm (T : E →L[𝕜] F) : ℝ :=
  √(T.hilbertSchmidtEnergy (exists_hilbertBasis 𝕜 E).choose_spec.choose).toReal

/-- The Hilbert–Schmidt norm may be computed in any Hilbert basis of the source. -/
theorem hilbertSchmidtNorm_eq_sqrt (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtNorm = √(T.hilbertSchmidtEnergy b).toReal := by
  rw [hilbertSchmidtNorm, hilbertSchmidtEnergy_indep T _ b]

/-- The Hilbert–Schmidt norm is the real value of the square root $`E_b(T)^{1/2}` of the energy,
computed in any Hilbert basis of the source. -/
theorem hilbertSchmidtNorm_eq_toReal_rpow (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtNorm = (T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)).toReal := by
  rw [T.hilbertSchmidtNorm_eq_sqrt b, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

/-- Embedding the target into its completion does not change the Hilbert–Schmidt norm. -/
@[simp]
theorem hilbertSchmidtNorm_toComplL_comp (T : E →L[𝕜] F) :
    ((UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L
      T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_toComplL_comp]

theorem hilbertSchmidtNorm_nonneg (T : E →L[𝕜] F) : 0 ≤ T.hilbertSchmidtNorm :=
  Real.sqrt_nonneg _

/-- The square of the Hilbert–Schmidt norm is the real value of the energy. -/
theorem sq_hilbertSchmidtNorm (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtNorm ^ 2 = (T.hilbertSchmidtEnergy b).toReal := by
  rw [T.hilbertSchmidtNorm_eq_sqrt b, Real.sq_sqrt ENNReal.toReal_nonneg]

omit [CompleteSpace E] in
/-- In a finite orthonormal basis, the squared Hilbert–Schmidt norm is the sum of squared
output norms. Completeness is supplied by the finite basis. -/
theorem sq_hilbertSchmidtNorm_eq_sum [Fintype ι] (T : E →L[𝕜] F)
    (b : OrthonormalBasis ι 𝕜 E) :
    letI := b.toBasis.finiteDimensional_of_finite
    letI := FiniteDimensional.completeSpace 𝕜 E
    T.hilbertSchmidtNorm ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
  let := b.toBasis.finiteDimensional_of_finite
  let := FiniteDimensional.completeSpace 𝕜 E
  rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis, hilbertSchmidtEnergy_def, tsum_fintype]
  simp [ENNReal.toReal_sum, ENNReal.toReal_pow]

omit [CompleteSpace E] in
/-- On a finite-dimensional source, the Hilbert–Schmidt norm is the Frobenius seminorm
{name}`TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
theorem hilbertSchmidtNorm_eq_frobenius [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    letI := FiniteDimensional.completeSpace 𝕜 E
    T.hilbertSchmidtNorm = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F T.toLinearMap := by
  let := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [T.hilbertSchmidtNorm_eq_sqrt b, T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (apply_nonneg _ _)]

omit [CompleteSpace E] in
/-- On a finite-dimensional source, the Hilbert–Schmidt norm is continuous for the operator
norm. -/
@[fun_prop]
theorem continuous_hilbertSchmidtNorm [FiniteDimensional 𝕜 E] :
    letI := FiniteDimensional.completeSpace 𝕜 E
    Continuous fun T : E →L[𝕜] F ↦ T.hilbertSchmidtNorm := by
  let := FiniteDimensional.completeSpace 𝕜 E
  have h (T : E →L[𝕜] F) :
      T.hilbertSchmidtNorm = √(∑ i, ‖T (stdOrthonormalBasis 𝕜 E i)‖ ^ 2) := by
    rw [← T.sq_hilbertSchmidtNorm_eq_sum, Real.sqrt_sq T.hilbertSchmidtNorm_nonneg]
  simp only [h]
  fun_prop

/-- For an operator of finite energy, the square of the Hilbert–Schmidt norm recovers the energy
without loss. -/
theorem ofReal_sq_hilbertSchmidtNorm (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h : T.hilbertSchmidtEnergy b ≠ ∞) :
    ENNReal.ofReal (T.hilbertSchmidtNorm ^ 2) = T.hilbertSchmidtEnergy b := by
  rw [T.sq_hilbertSchmidtNorm b, ENNReal.ofReal_toReal h]

/-- For an operator of finite energy, the squared column norms $`\|T b_i\|^2` sum in $`\mathbb{R}`
to the squared Hilbert–Schmidt norm. -/
theorem hasSum_sq_norm_apply (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h : T.hilbertSchmidtEnergy b ≠ ∞) :
    HasSum (fun i ↦ ‖T (b i)‖ ^ 2) (T.hilbertSchmidtNorm ^ 2) := by
  have hfin (i : ι) : ‖T (b i)‖ₑ ^ 2 ≠ ∞ := by simp
  rw [T.sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_def, ENNReal.tsum_toReal_eq hfin]
  have hs : Summable fun i ↦ (‖T (b i)‖ₑ ^ 2).toReal :=
    ENNReal.summable_toReal (by rwa [hilbertSchmidtEnergy_def] at h)
  simp_rw [ENNReal.toReal_pow, toReal_eNorm] at hs ⊢
  exact hs.hasSum

@[simp]
theorem hilbertSchmidtNorm_zero : (0 : E →L[𝕜] F).hilbertSchmidtNorm = 0 := by
  simp [hilbertSchmidtNorm]

/-- *Homogeneity of the Hilbert–Schmidt norm.* $`\|c \bullet T\|_{HS} = \|c\| \|T\|_{HS}`, for every
operator. -/
@[simp]
theorem hilbertSchmidtNorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).hilbertSchmidtNorm = ‖c‖ * T.hilbertSchmidtNorm := by
  simp [hilbertSchmidtNorm, ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- Negating an operator preserves its Hilbert–Schmidt norm. -/
@[simp]
theorem hilbertSchmidtNorm_neg (T : E →L[𝕜] F) :
    (-T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt (-T) b, hilbertSchmidtNorm_eq_sqrt T b, hilbertSchmidtEnergy_neg]

/-- *Rank-one operators.* The Hilbert–Schmidt norm of
$`\operatorname{rankOne}(\mathbb{k}, x, y) = \langle y, \cdot \rangle \bullet x` is $`\|x\| \|y\|`.
-/
@[simp]
theorem hilbertSchmidtNorm_rankOne (x : F) (y : E) :
    (InnerProductSpace.rankOne 𝕜 x y).hilbertSchmidtNorm = ‖x‖ * ‖y‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtEnergy_rankOne, ← mul_pow,
    ENNReal.toReal_pow, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm,
    Real.sqrt_sq (by positivity)]

/-- In finite dimension the identity has Hilbert–Schmidt norm
$`\sqrt{\operatorname{finrank}(\mathbb{k}, E)}`. (Completeness is automatic in finite dimension,
{name}`FiniteDimensional.completeSpace`, but is not an instance.) -/
@[simp]
theorem hilbertSchmidtNorm_id [FiniteDimensional 𝕜 E] :
    (ContinuousLinearMap.id 𝕜 E).hilbertSchmidtNorm = √(Module.finrank 𝕜 E) := by
  rw [hilbertSchmidtNorm_eq_sqrt _ (stdOrthonormalBasis 𝕜 E).toHilbertBasis,
    hilbertSchmidtEnergy_id]
  simp

/-- *Triangle inequality for the Hilbert–Schmidt norm.* If {lean}`S` has finite energy, then
$`\|S + T\|_{HS} \le \|S\|_{HS} + \|T\|_{HS}`. If {lean}`T` has infinite energy, so does $`S + T`,
whose Hilbert–Schmidt norm is then $`0` by convention. -/
theorem hilbertSchmidtNorm_add_le (S T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (hS : S.hilbertSchmidtEnergy b ≠ ∞) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  simp only [hilbertSchmidtNorm_eq_toReal_rpow _ b]
  have hS' : S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS
  refine ENNReal.toReal_le_add_of_top_imp_top (rpow_hilbertSchmidtEnergy_add_le S T b)
    (absurd · hS') (not_imp_not.1 fun hST ↦ ?_)
  -- `T = (S + T) + (-S)`, so `T` has finite energy when `S + T` does.
  have h1 := rpow_hilbertSchmidtEnergy_add_le (S + T) (-S) b
  rw [add_neg_cancel_comm, hilbertSchmidtEnergy_neg] at h1
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hST, hS'⟩) h1

/-- *Triangle inequality for the Hilbert–Schmidt norm* on a finite-dimensional source, where every
operator has finite energy: $`\|S + T\|_{HS} \le \|S\|_{HS} + \|T\|_{HS}`. -/
theorem hilbertSchmidtNorm_add_le_of_finiteDimensional [FiniteDimensional 𝕜 E] (S T : E →L[𝕜] F) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact hilbertSchmidtNorm_add_le S T b (S.hilbertSchmidtEnergy_ne_top b)

/-- *Hilbert–Schmidt domination of the operator norm.* An operator of finite energy satisfies
$`\|T\| \le \|T\|_{HS}`. -/
theorem norm_le_hilbertSchmidtNorm (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h : T.hilbertSchmidtEnergy b ≠ ∞) : ‖T‖ ≤ T.hilbertSchmidtNorm := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg T) T.hilbertSchmidtNorm_nonneg two_ne_zero,
    T.sq_hilbertSchmidtNorm b, ← toReal_eNorm, ← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono h (T.enorm_sq_le_hilbertSchmidtEnergy b)

/-- *Cauchy–Schwarz for the columns of a Hilbert–Schmidt operator.* For a finite orthonormal
family {lean}`v` indexed by {lean}`κ` and an operator {lean}`T` of finite energy,
$`\sum_i \|T(v(i))\| \le \sqrt{\operatorname{card}(\kappa)}\, \|T\|_{HS}`. -/
theorem sum_norm_apply_le_sqrt_card_mul_hilbertSchmidtNorm [Fintype κ] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (h : T.hilbertSchmidtEnergy b ≠ ∞) {v : κ → E}
    (hv : Orthonormal 𝕜 v) :
    ∑ i, ‖T (v i)‖ ≤ √(Fintype.card κ) * T.hilbertSchmidtNorm := by
  -- Extend the range of `v` to a Hilbert basis `c`; the columns `T (v i)` are among its columns.
  obtain ⟨w, c, hw, hc⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let f : κ → w := fun i ↦ ⟨v i, hw ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j hij ↦
    hv.linearIndependent.injective (congrArg Subtype.val hij)
  have hle : ∑ i, ‖T (v i)‖ₑ ^ 2 ≤ T.hilbertSchmidtEnergy c := by
    rw [hilbertSchmidtEnergy_def, hc]
    exact (tsum_fintype _).symm.trans_le
      (tsum_comp_le_tsum_of_injective hf (fun x : w ↦ ‖T x‖ₑ ^ 2))
  have hsq : ∑ i, ‖T (v i)‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm c]
    have := ENNReal.toReal_mono (hilbertSchmidtEnergy_indep T b c ▸ h) hle
    simpa [ENNReal.toReal_sum, ENNReal.toReal_pow] using this
  have hsum : (∑ i, ‖T (v i)‖) ^ 2 ≤ Fintype.card κ * T.hilbertSchmidtNorm ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq ..).trans ?_
    rw [Finset.card_univ]
    gcongr
  rw [← Real.sqrt_sq T.hilbertSchmidtNorm_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le hsum

/-- An energy bound $`E_b(S) \le r^2 E_c(T)`, with {lean}`T` of finite energy, gives the
Hilbert–Schmidt norm bound $`\|S\|_{HS} \le r \|T\|_{HS}`. -/
private theorem hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le [CompleteSpace F]
    (S : E →L[𝕜] H) (T : F →L[𝕜] G) (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F)
    (r : NNReal) (h : T.hilbertSchmidtEnergy c ≠ ∞)
    (hle : S.hilbertSchmidtEnergy b ≤ (r : ℝ≥0∞) ^ 2 * T.hilbertSchmidtEnergy c) :
    S.hilbertSchmidtNorm ≤ r * T.hilbertSchmidtNorm := by
  have hfin : (r : ℝ≥0∞) ^ 2 * T.hilbertSchmidtEnergy c ≠ ∞ := by
    simp [ENNReal.mul_eq_top, h]
  rw [← pow_le_pow_iff_left₀ S.hilbertSchmidtNorm_nonneg
    (by have := T.hilbertSchmidtNorm_nonneg; positivity) two_ne_zero,
    S.sq_hilbertSchmidtNorm b, mul_pow, T.sq_hilbertSchmidtNorm c]
  convert ENNReal.toReal_mono hfin hle using 1
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- *Left ideal inequality for the Hilbert–Schmidt norm.* If {lean}`T` has finite energy, then
$`\|A T\|_{HS} \le \|A\| \|T\|_{HS}`. -/
theorem hilbertSchmidtNorm_comp_le_left (A : F →L[𝕜] G) (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (h : T.hilbertSchmidtEnergy b ≠ ∞) :
    (A ∘L T).hilbertSchmidtNorm ≤ ‖A‖ * T.hilbertSchmidtNorm :=
  hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le _ T b b ‖A‖₊ h
    (by simpa [eNorm_eq_nnNorm] using hilbertSchmidtEnergy_comp_le_left A T b)

/-- *Left ideal inequality for the Hilbert–Schmidt norm* on a finite-dimensional source, where
every operator has finite energy: $`\|A T\|_{HS} \le \|A\| \|T\|_{HS}`. -/
theorem hilbertSchmidtNorm_comp_le_left_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).hilbertSchmidtNorm ≤ ‖A‖ * T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact hilbertSchmidtNorm_comp_le_left A T b (T.hilbertSchmidtEnergy_ne_top b)

/-- On a finite-dimensional source, the Hilbert–Schmidt norm is controlled by the operator norm:
$`\|T\|_{HS}^2 \le d \|T\|^2`, where $`d` is the dimension of the source. -/
theorem sq_hilbertSchmidtNorm_le_finrank_mul_sq_norm [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    T.hilbertSchmidtNorm ^ 2 ≤ Module.finrank 𝕜 E * ‖T‖ ^ 2 := by
  have h := T.hilbertSchmidtNorm_comp_le_left_of_finiteDimensional (ContinuousLinearMap.id 𝕜 E)
  rw [T.comp_id, hilbertSchmidtNorm_id] at h
  refine (pow_le_pow_left₀ T.hilbertSchmidtNorm_nonneg h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

section CompleteTarget

variable [CompleteSpace F]

/-- *Adjoint invariance of the Hilbert–Schmidt norm.* $`\|T^\dagger\|_{HS} = \|T\|_{HS}`. -/
@[simp]
theorem hilbertSchmidtNorm_adjoint (T : E →L[𝕜] F) :
    (adjoint T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [hilbertSchmidtNorm_eq_sqrt _ c, hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_adjoint T b c]

omit [CompleteSpace E] in
open TauCeti.UnitarilyInvariantSeminorm in
/-- *The Hilbert–Schmidt norm of the skew-adjoint difference $`A - A^\dagger`.* For {lean}`A` on a
finite-dimensional inner product space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`,
$`\|A - A^\dagger\|_{HS}^2 = 2 \|A\|_{HS}^2 - 2 \operatorname{Re} \operatorname{tr}(A^2)`. The
difference $`A - A^\dagger` is twice the skew-adjoint part of {lean}`A`. -/
theorem sq_hilbertSchmidtNorm_sub_adjoint [FiniteDimensional 𝕜 E] (A : E →L[𝕜] E) :
    letI := FiniteDimensional.completeSpace 𝕜 E
    (A - adjoint A).hilbertSchmidtNorm ^ 2 =
      2 * A.hilbertSchmidtNorm ^ 2 - 2 * RCLike.re (LinearMap.trace 𝕜 E (A ∘L A).toLinearMap) := by
  let := FiniteDimensional.completeSpace 𝕜 E
  -- The squared Frobenius seminorm expands along `A - A† = -A† + A`.
  rw [hilbertSchmidtNorm_eq_frobenius, hilbertSchmidtNorm_eq_frobenius, sub_eq_neg_add,
    toLinearMap_add, toLinearMap_neg, ← adjoint_toLinearMap, sq_frobenius_add]
  simp only [map_neg_eq_map, frobenius_adjoint, map_neg, LinearMap.adjoint_adjoint,
    LinearMap.neg_comp, toLinearMap_comp]
  ring

/-- *Two-sided ideal inequality for the Hilbert–Schmidt norm.* If {lean}`T` has finite energy, then
$`\|A T B\|_{HS} \le \|A\| \|T\|_{HS} \|B\|`. -/
theorem hilbertSchmidtNorm_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G)
    (B : E →L[𝕜] F) (c : HilbertBasis ι' 𝕜 F) (h : T.hilbertSchmidtEnergy c ≠ ∞) :
    (A ∘L T ∘L B).hilbertSchmidtNorm ≤ ‖A‖ * T.hilbertSchmidtNorm * ‖B‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [mul_right_comm]
  refine hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le _ T b c (‖A‖₊ * ‖B‖₊) h ?_
  rw [ENNReal.coe_mul, mul_pow, mul_right_comm]
  simpa [eNorm_eq_nnNorm] using hilbertSchmidtEnergy_comp_comp_le A T B b c

/-- *Right ideal inequality for the Hilbert–Schmidt norm.* If {lean}`T` has finite energy, then
$`\|T B\|_{HS} \le \|T\|_{HS} \|B\|`. -/
theorem hilbertSchmidtNorm_comp_le_right (T : F →L[𝕜] G) (B : E →L[𝕜] F)
    (c : HilbertBasis ι' 𝕜 F) (h : T.hilbertSchmidtEnergy c ≠ ∞) :
    (T ∘L B).hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm * ‖B‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [mul_comm]
  refine hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le _ T b c ‖B‖₊ h ?_
  rw [mul_comm]
  simpa [eNorm_eq_nnNorm] using hilbertSchmidtEnergy_comp_le_right T B b c

/-- *Right ideal inequality for the Hilbert–Schmidt norm* when the source of {lean}`T` is
finite-dimensional, so that {lean}`T` has finite energy: $`\|T B\|_{HS} \le \|T\|_{HS} \|B\|`. -/
theorem hilbertSchmidtNorm_comp_le_right_of_finiteDimensional [FiniteDimensional 𝕜 F]
    (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm * ‖B‖ := by
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  exact hilbertSchmidtNorm_comp_le_right T B c (T.hilbertSchmidtEnergy_ne_top c)

end CompleteTarget

end Norm

end ContinuousLinearMap
