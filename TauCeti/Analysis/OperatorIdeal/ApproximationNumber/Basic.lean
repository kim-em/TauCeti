/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Approximation numbers of bounded operators

For a bounded $`\Bbbk`-linear map $`T \colon E \to F` (a {name}`ContinuousLinearMap`) between
seminormed spaces, the $`n`-th approximation number $`a_n(T)` is the distance in operator norm
from $`T` to the bounded maps of rank at most $`n`:
$`a_n(T) = \inf \{\|T - R\| : \operatorname{rank} R \le n\}`. The indexing is zero-based, so
$`a_0(T) = \|T\|`. On finite-dimensional Hilbert spaces the approximation numbers are the singular
values, and in general they are the basic $`s`-number sequence measuring how well $`T` is
approximated by finite-rank maps.

The sequence {forward}`ContinuousLinearMap.singularValue` sends $`T` to a function
$`\mathbb{N} \to \mathbb{R}_{\ge 0}`. This file proves its elementary
calculus: the infimum characterization, antitonicity, the bound by the operator norm, the additive
and multiplicative index laws $`a_{m+n}(S + T) \le a_m(S) + a_n(T)` and
$`a_{m+n}(S T) \le a_m(S) a_n(T)`, the two-sided ideal inequality
$`a_n(A T B) \le \|A\| a_n(T) \|B\|`, scalar homogeneity, and Lipschitz continuity in operator norm.
It also defines the Ky Fan gauge $`K_k(T) = \sum_{n<k} a_n(T)`, the prefix sums from which the Ky
Fan operator ideals are built.

No completeness, finite dimension, or inner product is assumed: the scalars form any nontrivially
normed field and the spaces are seminormed. Spaces in different universes are allowed, so the
laws apply to rectangular maps.

## Main declarations

* {forward}`ContinuousLinearMap.singularValue`: the approximation numbers $`a_n(T)`.
* {forward}`ContinuousLinearMap.isGLB_singularValue`: $`a_n(T)` is the infimum of $`\|T - R\|` over
  bounded maps $`R` of rank at most $`n`.
* {forward}`ContinuousLinearMap.singularValue_eq_zero_of_rank_le`: $`a_n(T) = 0` when
  $`\operatorname{rank} T \le n`.
* {forward}`ContinuousLinearMap.singularValue_eq_zero_of_rank_domain_le`: $`a_n(T) = 0` when the
  source has rank at most $`n`.
* {forward}`ContinuousLinearMap.singularValue_zero`: $`a_0(T) = \|T\|`.
* {forward}`ContinuousLinearMap.antitone_singularValue`: $`n \mapsto a_n(T)` is antitone.
* {forward}`ContinuousLinearMap.iSup_singularValue`: $`\sup_n a_n(T) = \|T\|`.
* {forward}`ContinuousLinearMap.singularValue_add_index_le`: $`a_{m+n}(S + T) \le a_m(S) + a_n(T)`.
* {forward}`ContinuousLinearMap.singularValue_comp_add_le_mul`: $`a_{m+n}(S T) \le a_m(S) a_n(T)`.
* {forward}`ContinuousLinearMap.singularValue_comp_comp_le`: $`a_n(A T B) \le \|A\| a_n(T) \|B\|`.
* {forward}`ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one`: $`a_n(A T B) \le a_n(T)`
  for contractions $`A` and $`B`.
* {forward}`ContinuousLinearMap.singularValue_smul`: $`a_n(c T) = \|c\| a_n(T)`.
* {forward}`ContinuousLinearMap.lipschitzWith_singularValue`: $`T \mapsto a_n(T)` is $`1`-Lipschitz.
* {forward}`ContinuousLinearMap.kyFanGauge`: the Ky Fan gauge $`K_k(T) = \sum_{n<k} a_n(T)`.

## References

* A. Pietsch, _Eigenvalues and s-Numbers_, Cambridge Studies in Advanced Mathematics 13,
  Cambridge University Press (1987), §§2.2–2.3.
* I. C. Gohberg, M. G. Krein, _Introduction to the Theory of Linear Nonselfadjoint Operators_,
  Translations of Mathematical Monographs 18, AMS (1969), Chapter II.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

/-! ### The approximation numbers -/

/-- The {lean}`n`-th approximation number $`a_n(T)` of a bounded linear map {lean}`T`: the infimum
of the operator norms $`\|T - R\|` over all bounded linear maps $`R` of rank at most {lean}`n`. The
indexing is zero-based, so $`a_0(T) = \|T\|` ({forward}`singularValue_zero`).

On finite-dimensional Hilbert spaces these are the singular values of {lean}`T`. -/
noncomputable def singularValue (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  ⨅ R : {R : E →L[𝕜] F // R.rank ≤ n}, ‖T - R.val‖₊

/-- $`a_n(T)` is the infimum of $`\|T - R\|` over the bounded maps $`R` of rank at most {lean}`n`.
-/
theorem singularValue_def (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n = ⨅ R : {R : E →L[𝕜] F // R.rank ≤ n}, ‖T - R.val‖₊ := by
  rw [singularValue]

/-- *Approximation upper bound.* Every bounded map of rank at most {lean}`n` bounds $`a_n(T)`. -/
theorem singularValue_le_nnnorm_sub (T : E →L[𝕜] F) {n : ℕ} {R : E →L[𝕜] F} (hR : R.rank ≤ n) :
    T.singularValue n ≤ ‖T - R‖₊ := by
  rw [singularValue_def]
  exact ciInf_le (OrderBot.bddBelow _) (⟨R, hR⟩ : {R : E →L[𝕜] F // R.rank ≤ n})

/-- *Lower-bound characterization.* $`c \le a_n(T)` exactly when $`c \le \|T - R\|` for every
bounded map $`R` of rank at most {lean}`n`. -/
theorem le_singularValue_iff {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0} :
    c ≤ T.singularValue n ↔ ∀ R : E →L[𝕜] F, R.rank ≤ n → c ≤ ‖T - R‖₊ := by
  unfold singularValue
  exact le_ciInf_iff (f := fun R : {R : E →L[𝕜] F // R.rank ≤ n} ↦ ‖T - R.val‖₊)
    (OrderBot.bddBelow _) |>.trans Subtype.forall

/-- *Infimum formula.* $`a_n(T)` is the greatest lower bound of the operator norms $`\|T - R\|`
over the bounded maps $`R` of rank at most {lean}`n`. -/
theorem isGLB_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    IsGLB {x | ∃ R : E →L[𝕜] F, R.rank ≤ n ∧ ‖T - R‖₊ = x} (T.singularValue n) := by
  refine ⟨?_, fun c hc ↦ le_singularValue_iff.mpr fun R hR ↦ hc ⟨R, hR, rfl⟩⟩
  rintro _ ⟨R, hR, rfl⟩
  exact T.singularValue_le_nnnorm_sub hR

/-- *Near-best approximants.* If $`a_n(T) < c`, some bounded map of rank at most {lean}`n` lies
within operator-norm distance {lean}`c` of {lean}`T`. -/
theorem exists_rank_le_nnnorm_sub_lt {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0}
    (h : T.singularValue n < c) : ∃ R : E →L[𝕜] F, R.rank ≤ n ∧ ‖T - R‖₊ < c := by
  unfold singularValue at h
  obtain ⟨⟨R, hR⟩, hlt⟩ := exists_lt_of_ciInf_lt h
  exact ⟨R, hR, hlt⟩

/-- *Best approximants.* A bounded map {lean}`R` of rank at most {lean}`n` attains the infimum, that
is its distance to {lean}`T` is $`a_n(T)`, exactly when it is at least as close to {lean}`T` as
every other bounded map of rank at most {lean}`n`. -/
theorem singularValue_eq_nnnorm_sub_iff {T R : E →L[𝕜] F} {n : ℕ} (hR : R.rank ≤ n) :
    T.singularValue n = ‖T - R‖₊ ↔
      ∀ R' : E →L[𝕜] F, R'.rank ≤ n → ‖T - R‖₊ ≤ ‖T - R'‖₊ :=
  ⟨fun h _ hR' ↦ h ▸ T.singularValue_le_nnnorm_sub hR',
    fun hmin ↦ (T.singularValue_le_nnnorm_sub hR).antisymm (le_singularValue_iff.mpr hmin)⟩

/-- The approximation numbers are bounded by the operator norm. -/
theorem singularValue_le_nnnorm (T : E →L[𝕜] F) (n : ℕ) : T.singularValue n ≤ ‖T‖₊ := by
  simpa using T.singularValue_le_nnnorm_sub (R := 0) (by simp)

/-- *Vanishing from rank.* A bounded map of rank at most {lean}`n` has $`a_n(T) = 0`. -/
theorem singularValue_eq_zero_of_rank_le {T : E →L[𝕜] F} {n : ℕ} (hT : T.rank ≤ n) :
    T.singularValue n = 0 := by
  simpa using T.singularValue_le_nnnorm_sub hT

/-- *Dimension cutoff.* If the source has rank at most {lean}`n`, then $`a_n(T) = 0`. -/
theorem singularValue_eq_zero_of_rank_domain_le (T : E →L[𝕜] F) {n : ℕ}
    (hE : Module.rank 𝕜 E ≤ n) : T.singularValue n = 0 :=
  singularValue_eq_zero_of_rank_le <| Cardinal.lift_le_natCast_iff.mp <|
    (lift_rank_range_le (T : E →ₗ[𝕜] F)).trans (by simpa using hE)

/-- *Zeroth approximation number.* $`a_0(T) = \|T\|`, since only the zero map has rank $`0`. -/
@[simp]
theorem singularValue_zero (T : E →L[𝕜] F) : T.singularValue 0 = ‖T‖₊ := by
  refine (T.singularValue_le_nnnorm 0).antisymm (le_singularValue_iff.mpr fun R hR ↦ ?_)
  obtain rfl : R = 0 := rank_eq_zero_iff.mp (by simpa using hR)
  simp

/-- The approximation numbers form an antitone sequence. -/
theorem antitone_singularValue (T : E →L[𝕜] F) : Antitone T.singularValue :=
  fun _ _ hmn ↦ le_singularValue_iff.mpr fun _ hR ↦
    T.singularValue_le_nnnorm_sub (hR.trans (by exact_mod_cast hmn))

/-- The approximation numbers are bounded above by the operator norm. -/
theorem bddAbove_range_singularValue (T : E →L[𝕜] F) : BddAbove (Set.range T.singularValue) :=
  ⟨‖T‖₊, Set.forall_mem_range.2 T.singularValue_le_nnnorm⟩

/-- The supremum of the approximation numbers is the operator norm, attained at $`a_0(T)`. -/
@[simp]
theorem iSup_singularValue (T : E →L[𝕜] F) : ⨆ n, T.singularValue n = ‖T‖₊ :=
  (ciSup_le T.singularValue_le_nnnorm).antisymm
    (T.singularValue_zero ▸ le_ciSup T.bddAbove_range_singularValue 0)

/-- The approximation numbers of the zero map vanish. -/
@[simp]
theorem zero_singularValue (n : ℕ) : (0 : E →L[𝕜] F).singularValue n = 0 :=
  singularValue_eq_zero_of_rank_le (by simp)

/-- *Mixed-index additive inequality.* $`a_{m+n}(S + T) \le a_m(S) + a_n(T)`. -/
theorem singularValue_add_index_le (S T : E →L[𝕜] F) (m n : ℕ) :
    (S + T).singularValue (m + n) ≤ S.singularValue m + T.singularValue n := by
  rw [S.singularValue_def m, T.singularValue_def n]
  refine NNReal.le_iInf_add_iInf fun R₁ R₂ ↦
    ((S + T).singularValue_le_nnnorm_sub (R := R₁.val + R₂.val) <|
      (rank_add_le_of_le R₁.property R₂.property).trans_eq (Nat.cast_add m n).symm).trans ?_
  rw [add_sub_add_comm]
  exact nnNorm_add_le _ _

/-- *Perturbative triangle bound.* $`a_n(S + T) \le a_n(S) + \|T\|`. -/
theorem singularValue_add_le (S T : E →L[𝕜] F) (n : ℕ) :
    (S + T).singularValue n ≤ S.singularValue n + ‖T‖₊ := by
  simpa using S.singularValue_add_index_le T n 0

/-- *Lipschitz bound at a fixed index.* $`|a_n(S) - a_n(T)| \le \|S - T\|`. -/
theorem abs_singularValue_sub_singularValue_le (S T : E →L[𝕜] F) (n : ℕ) :
    |(S.singularValue n : ℝ) - T.singularValue n| ≤ ‖S - T‖ := by
  have key (S T : E →L[𝕜] F) : (S.singularValue n : ℝ) ≤ T.singularValue n + ‖S - T‖ := by
    have := T.singularValue_add_le (S - T) n
    rw [add_sub_cancel] at this
    exact_mod_cast this
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (key S T), sub_le_iff_le_add'.mpr (norm_sub_rev T S ▸ key T S)⟩

/-- *Lipschitz continuity.* At each index, $`T \mapsto a_n(T)` is $`1`-Lipschitz in operator norm.
-/
theorem lipschitzWith_singularValue (n : ℕ) :
    LipschitzWith 1 fun T : E →L[𝕜] F ↦ T.singularValue n :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    simpa [NNReal.dist_eq, dist_eq_norm] using abs_singularValue_sub_singularValue_le S T n

/-- *Norm continuity.* At each index, $`T \mapsto a_n(T)` is continuous in operator norm. -/
@[fun_prop]
theorem continuous_singularValue (n : ℕ) : Continuous fun T : E →L[𝕜] F ↦ T.singularValue n :=
  (lipschitzWith_singularValue n).continuous

/-- *Mixed-index product inequality.* $`a_{m+n}(S T) \le a_m(S) a_n(T)`. -/
theorem singularValue_comp_add_le_mul (S : F →L[𝕜] G) (T : E →L[𝕜] F) (m n : ℕ) :
    (S.comp T).singularValue (m + n) ≤ S.singularValue m * T.singularValue n := by
  rw [S.singularValue_def m, T.singularValue_def n]
  refine NNReal.le_iInf_mul fun R₁ ↦ NNReal.le_mul_iInf fun R₂ ↦ ?_
  -- `S T - (R₁ T + (S - R₁) R₂) = (S - R₁)(T - R₂)`, and the subtracted map has rank `≤ m + n`.
  have h₁ : (R₁.val.comp T).rank ≤ m := by
    rw [toLinearMap_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans R₁.property
  have hrank : (R₁.val.comp T + (S - R₁.val).comp R₂.val).rank ≤ ↑(m + n) :=
    (rank_add_le_of_le h₁ ((S - R₁.val).rank_comp_le_of_rank_le R₂.property)).trans_eq
      (Nat.cast_add m n).symm
  refine ((S.comp T).singularValue_le_nnnorm_sub hrank).trans ?_
  have : S.comp T - (R₁.val.comp T + (S - R₁.val).comp R₂.val) = (S - R₁.val).comp (T - R₂.val)
      := by
    simp only [comp_sub, sub_comp]
    abel
  rw [this]
  exact opNNNorm_comp_le _ _

/-- Postcomposition with a bounded map scales approximation numbers by at most its norm. -/
theorem singularValue_comp_le_left (A : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (A.comp T).singularValue n ≤ ‖A‖₊ * T.singularValue n := by
  simpa using A.singularValue_comp_add_le_mul T 0 n

/-- Precomposition with a bounded map scales approximation numbers by at most its norm. -/
theorem singularValue_comp_le_right (T : F →L[𝕜] G) (B : E →L[𝕜] F) (n : ℕ) :
    (T.comp B).singularValue n ≤ T.singularValue n * ‖B‖₊ := by
  simpa using T.singularValue_comp_add_le_mul B n 0

/-- *Two-sided ideal inequality.* $`a_n(A T B) \le \|A\| a_n(T) \|B\|`. -/
theorem singularValue_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) (n : ℕ) :
    (A.comp (T.comp B)).singularValue n ≤ ‖A‖₊ * T.singularValue n * ‖B‖₊ :=
  (A.singularValue_comp_le_left _ n).trans <| by
    rw [mul_assoc]
    gcongr
    exact T.singularValue_comp_le_right B n

/-- *Compression by contractions.* $`a_n(A T B) \le a_n(T)` when $`\|A\| \le 1` and $`\|B\| \le 1`.
-/
theorem singularValue_comp_comp_le_of_norm_le_one {A : G →L[𝕜] H} {B : E →L[𝕜] F}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (T : F →L[𝕜] G) (n : ℕ) :
    (A.comp (T.comp B)).singularValue n ≤ T.singularValue n := by
  have hA' : ‖A‖₊ ≤ 1 := mod_cast hA
  have hB' : ‖B‖₊ ≤ 1 := mod_cast hB
  calc (A.comp (T.comp B)).singularValue n ≤ ‖A‖₊ * T.singularValue n * ‖B‖₊ :=
        A.singularValue_comp_comp_le T B n
    _ ≤ 1 * T.singularValue n * 1 := by gcongr
    _ = T.singularValue n := by simp

/-- *Scalar homogeneity.* $`a_n(c T) = \|c\| a_n(T)`. -/
@[simp]
theorem singularValue_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).singularValue n = ‖c‖₊ * T.singularValue n := by
  have hle (c : 𝕜) (T : E →L[𝕜] F) : (c • T).singularValue n ≤ ‖c‖₊ * T.singularValue n := by
    unfold singularValue
    rw [NNReal.mul_iInf]
    refine le_ciInf fun R ↦ ((c • T).singularValue_le_nnnorm_sub (R := c • R.val)
      ((Submodule.rank_mono (LinearMap.range_smul_le_range _ c)).trans R.property)).trans ?_
    rw [← smul_sub]
    exact nnNorm_smul_le _ _
  refine (hle c T).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ‖c‖₊ * T.singularValue n = ‖c‖₊ * (c⁻¹ • c • T).singularValue n := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).singularValue n) := by gcongr; exact hle _ _
    _ = (c • T).singularValue n := by
        rw [← mul_assoc, nnNorm_inv, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]

/-! ### The Ky Fan gauge -/

/-- The Ky Fan gauge $`K_k(T) = \sum_{n<k} a_n(T)`: the sum of the first {lean}`k` approximation
numbers of {lean}`T`. -/
noncomputable def kyFanGauge (T : E →L[𝕜] F) (k : ℕ) : ℝ≥0 :=
  ∑ n ∈ Finset.range k, T.singularValue n

/-- $`K_k(T)` is the sum of the approximation numbers $`a_n(T)` for $`n < k`. -/
theorem kyFanGauge_def (T : E →L[𝕜] F) (k : ℕ) :
    T.kyFanGauge k = ∑ n ∈ Finset.range k, T.singularValue n := by
  rw [kyFanGauge]

/-- Each finite Ky Fan gauge is continuous for the operator norm topology. -/
@[fun_prop]
theorem continuous_kyFanGauge (k : ℕ) :
    Continuous fun T : E →L[𝕜] F ↦ T.kyFanGauge k := by
  simp only [kyFanGauge_def]
  exact continuous_finsetSum _ fun n _ ↦ continuous_singularValue n

/-- The empty Ky Fan gauge vanishes. -/
@[simp]
theorem kyFanGauge_zero (T : E →L[𝕜] F) : T.kyFanGauge 0 = 0 := by
  simp [kyFanGauge]

/-- Each Ky Fan gauge adds the next approximation number to the previous one. -/
theorem kyFanGauge_succ (T : E →L[𝕜] F) (k : ℕ) :
    T.kyFanGauge (k + 1) = T.kyFanGauge k + T.singularValue k :=
  Finset.sum_range_succ _ _

/-- The first Ky Fan gauge is the operator norm: $`K_1(T) = \|T\|`. -/
@[simp]
theorem kyFanGauge_one (T : E →L[𝕜] F) : T.kyFanGauge 1 = ‖T‖₊ := by
  simp [kyFanGauge_succ]

/-- The Ky Fan gauge is monotone in the number of summands. -/
theorem monotone_kyFanGauge (T : E →L[𝕜] F) : Monotone T.kyFanGauge :=
  fun _ _ hkl ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hkl)

/-- *Ky Fan lower comparison.* For $`0 < k`, $`\|T\| \le K_k(T)`. -/
theorem nnnorm_le_kyFanGauge (T : E →L[𝕜] F) {k : ℕ} (hk : 0 < k) : ‖T‖₊ ≤ T.kyFanGauge k :=
  T.kyFanGauge_one ▸ T.monotone_kyFanGauge hk

/-- *Ky Fan upper comparison.* $`K_k(T) \le k \|T\|`. -/
theorem kyFanGauge_le_mul_nnnorm (T : E →L[𝕜] F) (k : ℕ) : T.kyFanGauge k ≤ k * ‖T‖₊ := by
  simpa [kyFanGauge] using
    Finset.sum_le_sum fun n (_ : n ∈ Finset.range k) ↦ T.singularValue_le_nnnorm n

/-- *Ky Fan comparison with the last term.* Since the approximation numbers decrease,
$`(k + 1) a_k(T) \le K_{k+1}(T)`. -/
theorem mul_singularValue_le_kyFanGauge_succ (T : E →L[𝕜] F) (k : ℕ) :
    (k + 1) * T.singularValue k ≤ T.kyFanGauge (k + 1) := by
  simpa [kyFanGauge] using Finset.card_nsmul_le_sum (Finset.range (k + 1)) T.singularValue
    (T.singularValue k) fun n hn ↦
      T.antitone_singularValue (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))

/-- *Ky Fan homogeneity.* $`K_k(c T) = \|c\| K_k(T)`. -/
@[simp]
theorem kyFanGauge_smul (c : 𝕜) (T : E →L[𝕜] F) (k : ℕ) :
    (c • T).kyFanGauge k = ‖c‖₊ * T.kyFanGauge k := by
  simp [kyFanGauge, Finset.mul_sum]

/-- *Ky Fan two-sided ideal inequality.* $`K_k(A T B) \le \|A\| K_k(T) \|B\|`. -/
theorem kyFanGauge_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) (k : ℕ) :
    (A.comp (T.comp B)).kyFanGauge k ≤ ‖A‖₊ * T.kyFanGauge k * ‖B‖₊ := by
  simp only [kyFanGauge, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun n _ ↦ singularValue_comp_comp_le A T B n

end ContinuousLinearMap
