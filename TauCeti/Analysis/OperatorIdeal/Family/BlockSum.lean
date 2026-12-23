/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.BlockSum
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric-gauge ideals of orthogonal block sums

For a symmetric gauge $`\Phi` and bounded maps $`T_1`, a continuous $`\Bbbk`-linear map from $`E_1`
to $`F_1`, and $`T_2`, a continuous $`\Bbbk`-linear map from $`E_2` to $`F_2`,, this file computes
the induced gauge $`\Phi(T_1 \oplus T_2) = \Phi_\infty(n \mapsto a_n(T_1 \oplus T_2))` of the block
sum $`T_1 \oplus T_2 = \operatorname{withLpProdMap}(T_1, p, T_2)`, and bounds it by the gauges of
the blocks:

$`\max \Phi(T_1) \Phi(T_2) \le \Phi(T_1 \oplus T_2) \le \Phi(T_1) + \Phi(T_2)`.

In particular, $`T_1 \oplus T_2` has finite gauge, that is, lies in the operator ideal attached to
$`\Phi`, exactly when both blocks do.

* *Block formula.* On Hilbert blocks, the approximation numbers of $`T_1 \oplus T_2` are the
  generalized decreasing merge $`a(T_1) \mathbin{\sqcup\!\downarrow} a(T_2)` of those of the blocks
  ({name}`ContinuousLinearMap.singularValue_withLpProdMap`), so $`\Phi(T_1 \oplus T_2)` is the
  extended gauge of that merge. As this does not depend on the exponent $`p`, neither does
  $`\Phi(T_1 \oplus T_2)`.
* *Lower bound.* Each block is the compression of $`T_1 \oplus T_2` by the contractive inclusion of
  a factor and the contractive projection onto a factor, so its gauge is at most
  $`\Phi(T_1 \oplus T_2)` by the ideal inequality. This holds for bounded maps between arbitrary
  seminormed spaces, as does the identity $`\Phi(T_1 \oplus 0) = \Phi(T_1)`.
* *Upper bound.* For decreasing sequences,
  $`\Phi_\infty(a \mathbin{\sqcup\!\downarrow} b) \le \Phi_\infty(a) + \Phi_\infty(b)`: realising
  $`a` and $`b` as the approximation numbers of diagonal operators on $`\mathcal{l}^2`, the
  orthogonal block sum of these is the sum $`(D_1 \oplus 0) + (0 \oplus D_2)` of maps between
  Hilbert spaces, so subadditivity of the induced gauge applies. As the approximation numbers of
  $`T_1 \oplus T_2` are always at most the merge of those of the blocks, the bound
  $`\Phi(T_1 \oplus T_2) \le \Phi(T_1) + \Phi(T_2)` holds for bounded maps between arbitrary
  seminormed spaces.

## Main results

* {forward}`TauCeti.SymmetricGauge.opGauge_withLpProdMap`:
  $`\Phi(T_1 \oplus T_2) = \Phi_\infty(a(T_1) \mathbin{\sqcup\!\downarrow} a(T_2))`.
* {forward}`TauCeti.SymmetricGauge.opGauge_le_opGauge_withLpProdMap_left`,
  {forward}`TauCeti.SymmetricGauge.opGauge_le_opGauge_withLpProdMap_right`:
  $`\Phi(T_i) \le \Phi(T_1 \oplus T_2)`.
* {forward}`TauCeti.SymmetricGauge.opGauge_withLpProdMap_zero_right`,
  {forward}`TauCeti.SymmetricGauge.opGauge_withLpProdMap_zero_left`:
  $`\Phi(T_1 \oplus 0) = \Phi(T_1)` and $`\Phi(0 \oplus T_2) = \Phi(T_2)`.
* {forward}`TauCeti.SymmetricGauge.extend_decreasingMerge_le`:
  $`\Phi_\infty(a \mathbin{\sqcup\!\downarrow} b) \le \Phi_\infty(a) + \Phi_\infty(b)`.
* {forward}`TauCeti.SymmetricGauge.opGauge_withLpProdMap_le_add`:
  $`\Phi(T_1 \oplus T_2) \le \Phi(T_1) + \Phi(T_2)`.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs 18, AMS (1969), Chapter III.
* B. Simon, _Trace Ideals and Their Applications_, 2nd ed., Mathematical Surveys and Monographs
  120, AMS (2005), Chapter 1.
-/

public section

open ContinuousLinearMap
open scoped ENNReal NNReal lp

namespace TauCeti

namespace SymmetricGauge

variable (Φ : SymmetricGauge) {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Seminormed

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

/-- *Lower bound by the first block.* The gauge of the first block is at most that of the block
sum: $`\Phi(T_1) \le \Phi(T_1 \oplus T_2)`. -/
theorem opGauge_le_opGauge_withLpProdMap_left (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) :
    Φ.opGauge T₁ ≤ Φ.opGauge (T₁.withLpProdMap p T₂) := by
  -- `T₁` is the compression of `T₁ ⊕ T₂` to the first factors.
  have h : T₁ = WithLp.fstL p 𝕜 F₁ F₂ ∘L T₁.withLpProdMap p T₂ ∘L
      ((WithLp.prodContinuousLinearEquiv p 𝕜 E₁ E₂).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl 𝕜 E₁ E₂) := by
    ext x
    simp
  conv_lhs => rw [h]
  exact Φ.opGauge_comp_comp_le_self (WithLp.norm_fstL_le_one ..) _
    (WithLp.norm_prodContinuousLinearEquiv_symm_comp_inl_le_one ..)

/-- *Lower bound by the second block.* The gauge of the second block is at most that of the block
sum: $`\Phi(T_2) \le \Phi(T_1 \oplus T_2)`. -/
theorem opGauge_le_opGauge_withLpProdMap_right (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) :
    Φ.opGauge T₂ ≤ Φ.opGauge (T₁.withLpProdMap p T₂) := by
  -- `T₂` is the compression of `T₁ ⊕ T₂` to the second factors.
  have h : T₂ = WithLp.sndL p 𝕜 F₁ F₂ ∘L T₁.withLpProdMap p T₂ ∘L
      ((WithLp.prodContinuousLinearEquiv p 𝕜 E₁ E₂).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr 𝕜 E₁ E₂) := by
    ext x
    simp
  conv_lhs => rw [h]
  exact Φ.opGauge_comp_comp_le_self (WithLp.norm_sndL_le_one ..) _
    (WithLp.norm_prodContinuousLinearEquiv_symm_comp_inr_le_one ..)

/-- A block sum with a zero second block has the gauge of its first block:
$`\Phi(T_1 \oplus 0) = \Phi(T_1)`. -/
@[simp]
theorem opGauge_withLpProdMap_zero_right (T₁ : E₁ →L[𝕜] F₁) :
    Φ.opGauge (T₁.withLpProdMap p (0 : E₂ →L[𝕜] F₂)) = Φ.opGauge T₁ := by
  refine le_antisymm ?_ (Φ.opGauge_le_opGauge_withLpProdMap_left T₁ 0)
  -- `T₁ ⊕ 0` factors through `T₁` by projecting onto and including the first factors.
  have h : T₁.withLpProdMap p (0 : E₂ →L[𝕜] F₂) =
      ((WithLp.prodContinuousLinearEquiv p 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl 𝕜 F₁ F₂) ∘L T₁ ∘L WithLp.fstL p 𝕜 E₁ E₂ := by
    ext x
    simp
  rw [h]
  exact Φ.opGauge_comp_comp_le_self
    (WithLp.norm_prodContinuousLinearEquiv_symm_comp_inl_le_one ..) _ (WithLp.norm_fstL_le_one ..)

/-- A block sum with a zero first block has the gauge of its second block:
$`\Phi(0 \oplus T_2) = \Phi(T_2)`. -/
@[simp]
theorem opGauge_withLpProdMap_zero_left (T₂ : E₂ →L[𝕜] F₂) :
    Φ.opGauge ((0 : E₁ →L[𝕜] F₁).withLpProdMap p T₂) = Φ.opGauge T₂ := by
  refine le_antisymm ?_ (Φ.opGauge_le_opGauge_withLpProdMap_right 0 T₂)
  -- `0 ⊕ T₂` factors through `T₂` by projecting onto and including the second factors.
  have h : (0 : E₁ →L[𝕜] F₁).withLpProdMap p T₂ =
      ((WithLp.prodContinuousLinearEquiv p 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr 𝕜 F₁ F₂) ∘L T₂ ∘L WithLp.sndL p 𝕜 E₁ E₂ := by
    ext x
    simp
  rw [h]
  exact Φ.opGauge_comp_comp_le_self
    (WithLp.norm_prodContinuousLinearEquiv_symm_comp_inr_le_one ..) _ (WithLp.norm_sndL_le_one ..)

end Seminormed

section InnerProductSpace

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

/-- *Symmetric-gauge block formula.* For bounded maps from Hilbert spaces into inner product spaces,
the gauge of the block sum is the extended gauge of the generalized decreasing merge of the
approximation numbers of the blocks:
$`\Phi(T_1 \oplus T_2) = \Phi_\infty(a(T_1) \mathbin{\sqcup\!\downarrow} a(T_2))`. -/
theorem opGauge_withLpProdMap {F₁ F₂ : Type*}
    [SeminormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [SeminormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) :
    Φ.opGauge (T₁.withLpProdMap p T₂) =
      Φ.extend fun n ↦ (↑(decreasingMerge T₁.singularValue T₂.singularValue n) : ℝ≥0∞) := by
  simp only [opGauge_def, singularValue_withLpProdMap]

/-- *Extended gauge of a decreasing merge.* For decreasing sequences {lean}`a` and {lean}`b`, the
extended gauge of their generalized decreasing merge is at most the sum of their extended gauges:
$`\Phi_\infty(a \mathbin{\sqcup\!\downarrow} b) \le \Phi_\infty(a) + \Phi_\infty(b)`. -/
theorem extend_decreasingMerge_le {a b : ℕ → ℝ≥0} (ha : Antitone a) (hb : Antitone b) :
    Φ.extend (fun n ↦ (↑(decreasingMerge a b n) : ℝ≥0∞)) ≤
      Φ.extend (fun n ↦ (a n : ℝ≥0∞)) + Φ.extend (fun n ↦ (b n : ℝ≥0∞)) := by
  -- Realise `a` and `b` as the approximation numbers of diagonal operators on real `ℓ²`.
  obtain ⟨d₁, rfl⟩ := lp.exists_singularValue_diagonalCLM_eq (𝕜 := ℝ) (p := 2) ha
  obtain ⟨d₂, rfl⟩ := lp.exists_singularValue_diagonalCLM_eq (𝕜 := ℝ) (p := 2) hb
  set D₁ : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) := lp.diagonalCLM d₁
  set D₂ : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) := lp.diagonalCLM d₂
  -- The orthogonal block sum of the diagonal operators is the sum `(D₁ ⊕ 0) + (0 ⊕ D₂)` of maps
  -- between Hilbert spaces, so subadditivity of the induced gauge applies.
  rw [← Φ.opGauge_withLpProdMap (p := 2), ← opGauge_def, ← opGauge_def]
  calc Φ.opGauge (D₁.withLpProdMap 2 D₂)
      = Φ.opGauge (D₁.withLpProdMap 2 (0 : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)) +
          (0 : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)).withLpProdMap 2 D₂) := by
        rw [← withLpProdMap_add, add_zero, zero_add]
    _ ≤ Φ.opGauge (D₁.withLpProdMap 2 (0 : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ))) +
          Φ.opGauge ((0 : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)).withLpProdMap 2 D₂) :=
        Φ.opGauge_add_le _ _
    _ = Φ.opGauge D₁ + Φ.opGauge D₂ := by simp

end InnerProductSpace

section UpperBound

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

/-- *Upper bound for block sums.* The gauge of the block sum is at most the sum of the gauges of
the blocks: $`\Phi(T_1 \oplus T_2) \le \Phi(T_1) + \Phi(T_2)`. -/
theorem opGauge_withLpProdMap_le_add (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) :
    Φ.opGauge (T₁.withLpProdMap p T₂) ≤ Φ.opGauge T₁ + Φ.opGauge T₂ := by
  simp only [opGauge_def]
  exact (Φ.extend_mono fun n ↦ ENNReal.coe_le_coe.2 (singularValue_withLpProdMap_le T₁ T₂ n)).trans
    (Φ.extend_decreasingMerge_le T₁.antitone_singularValue T₂.antitone_singularValue)

end UpperBound

end SymmetricGauge

end TauCeti
