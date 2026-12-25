/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Volume
public import TauCeti.LinearAlgebra.Span.LeadingPairs
import TauCeti.LinearAlgebra.Matrix.Determinant.SharedColumns
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume ratio of two Bessel frames modulo their shared vectors

Let $`J` be the split form of $`r` hyperbolic planes, a positive part $`X_0` indexed by $`\kappa`
and one vector $`z` of norm $`-1`, with frame $`f = (e_0, \ldots, e_{r-1}, z)`, and let $`V_-` be
the $`-1` eigenspace of $`J`. For $`\gamma, y` in the unitary group of $`J`,
$`\operatorname{besselFrameVolumeRatio}(\gamma, y)` is the ratio $`\nu_{\gamma}(y)` of the volumes
of the projections of $`\gamma f` and $`f` to $`y V_-`.

If the flags of $`f` and $`\gamma f` share vectors from index $`j` on, with one common pair of
leading coefficients $`c` and $`1`, {forward_lean}`c * star c = 1`
({forward}`TauCeti.BesselNormOnePairOccursFrom`), then $`\nu_{\gamma}(y)` can be computed on the
subframe $`e_0, \ldots, e_{i-1}, z` for any $`i \le r` with $`\min r j \le i`, in any family
$`\omega` of vectors of $`y V_- \cap I^{\perp}`, $`I = A \cap \gamma A`, $`A` the span of the
$`e_a`, that pairs perfectly with the subframe
({forward}`TauCeti.IsBesselNegativeFrame.besselFrameVolumeRatio_eq`).

## Main definitions and results

* {forward}`TauCeti.BesselNormOnePairOccursFrom`: norm-one pairs occur for $`\gamma` from index
  $`j`.
* {forward}`TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq`: the shared vectors as
  combinations of the frame and of its image under $`\gamma`.
* {forward}`TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_of_notMem_range_besselSubframe`:
  the shared vectors at the frame indices outside the subframe.
* {forward}`TauCeti.IsBesselNegativeFrame`: the columns of $`\omega` lie in $`y V_-`, are orthogonal
  to $`A \cap \gamma A` and pair perfectly with the subframe.
* {forward}`TauCeti.conjTranspose_mul_splitGram_mul_submatrix_besselFrame`: the products of
  $`\omega` with a frame $`g f` factor through the matrix $`f^{\mathsf{H}} (1 - J) y^{-1} g f`.
* {forward}`TauCeti.IsBesselNegativeFrame.besselFrameVolumeRatio_eq`: the volume ratio modulo the
  shared vectors.

Adapted from the source's predicate PairOccursAt and the source's predicate NormOnePairOccursFrom
([src/New/Spanning/Unfolding/Terms.lean][Terms]) and from the source's subframe index function,
the source's predicate IsNegativeBasis and the source's volume ratio lemma for negative bases
([src/New/Spanning/RemainingTerms/OneRealPlace.lean][OneRealPlace]) in
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a], which descends from lsernau/grh-lean.

[Terms]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/Unfolding/Terms.lean
[OneRealPlace]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/RemainingTerms/OneRealPlace.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix

namespace TauCeti

section Pairs

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

/-- Norm-one pairs occur for {lean}`γ` from index {lean}`j`: for one $`c` with
{forward_lean}`c * star c = 1` and every index $`b \ge j` of the frame
$`(e_0, \ldots, e_{\varrho-1}, z)`, the flags of the frame and of its image under {lean}`γ` share a
vector whose coefficients at $`b` are $`c` and $`1` respectively. -/
def BesselNormOnePairOccursFrom (j : ℕ) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    Prop :=
  ∃ c : R, c * star c = 1 ∧ ∀ b : Fin (ϱ + 1), j ≤ b →
    PairOccursInColumnsAt ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
      besselFrame)ᵀ (γ.submatrix id besselFrame)ᵀ b c 1

/-- Unfolds {name}`BesselNormOnePairOccursFrom`: there is one $`c` with
{forward_lean}`c * star c = 1` such that, for every index $`b \ge j` of the frame, a pair with
leading coefficients $`c` and $`1` occurs at $`b` in the columns of the frame and of its image under
{lean}`γ`. -/
theorem besselNormOnePairOccursFrom_iff {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} :
    BesselNormOnePairOccursFrom j γ ↔ ∃ c : R, c * star c = 1 ∧ ∀ b : Fin (ϱ + 1), j ≤ b →
      PairOccursInColumnsAt ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
        besselFrame)ᵀ (γ.submatrix id besselFrame)ᵀ b c 1 := .rfl

/-- If norm-one pairs occur for {lean}`γ` from {lean}`j`, then for every index $`b \ge j` a
combination $`x` of the frame $`f` equals a combination $`x'` of $`\gamma f`, where $`x` and $`x'`
vanish above {lean}`b`, $`x(b) \cdot \operatorname{star}(x(b)) = 1` and $`x'(b) = 1`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (hγ : BesselNormOnePairOccursFrom j γ)
    {b : Fin (ϱ + 1)} (hb : j ≤ b) :
    ∃ x x' : Fin (ϱ + 1) → R,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧
      x b * star (x b) = 1 ∧ x' b = 1 ∧ ∀ a, b < a → x a = 0 ∧ x' a = 0 := by
  obtain ⟨c, hc, hpair⟩ := besselNormOnePairOccursFrom_iff.1 hγ
  obtain ⟨x, x', hsum, hxb, hx'b, habove⟩ :=
    pairOccursInColumnsAt_iff_exists_sum_eq.1 (hpair b hb)
  exact ⟨x, x', by simpa [mulVec_eq_sum] using hsum, hxb ▸ hc, hx'b,
    fun a ha ↦ habove a (not_le.2 ha)⟩

end Pairs

section Subframe

variable {ϱ i : ℕ}

/-- If norm-one pairs occur for {lean}`γ` from {lean}`j` and {lean}`min ϱ j ≤ i`, then for every
index {lean}`b` of the frame outside the subframe $`e_0, \ldots, e_{i-1}, z`, a combination $`x` of
the frame $`f` with no $`z` coefficient equals a combination $`x'` of $`\gamma f`, where $`x` and
$`x'` vanish above {lean}`b` and have coefficients of the same nonzero norm at {lean}`b`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_of_notMem_range_besselSubframe
    {𝕜 κ : Type*} [RCLike 𝕜] [DecidableEq κ] {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜} (hγ : BesselNormOnePairOccursFrom j γ)
    {hi : i ≤ ϱ} (hij : min ϱ j ≤ i) {b : Fin (ϱ + 1)} (hb : b ∉ Set.range (besselSubframe hi)) :
    ∃ x x' : Fin (ϱ + 1) → 𝕜,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧ x (Fin.last ϱ) = 0 ∧
      ‖x b‖ = ‖x' b‖ ∧ x' b ≠ 0 ∧ ∀ a, b < a → x a = 0 ∧ x' a = 0 := by
  obtain ⟨hle, hne⟩ := not_or.1 ((mem_range_besselSubframe_iff hi).not.1 hb)
  obtain ⟨x, x', hshare, hxb, hx'b, habove⟩ :=
    hγ.exists_mulVec_eq (b := b) (by have := Fin.val_lt_last hne; omega)
  refine ⟨x, x', hshare, (habove _ (Fin.lt_last_iff_ne_last.2 hne)).1, ?_, by simp [hx'b], habove⟩
  rw [hx'b, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (by simpa [sq] using congrArg norm hxb)

end Subframe

variable {r i : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J

/-- The columns of {lean}`ω` are vectors of $`y V_- \cap I^{\perp}` adapted to the subframe
$`e_0, \ldots, e_{i-1}, z`, where $`V_-` is the $`-1` eigenspace of {name}`J`,
$`I = A \cap \gamma A` and $`A` is the span of the $`e_a`: they lie in $`y V_-`, they are orthogonal
for {name}`J` to every vector of $`A` that is the image under {lean}`γ` of a combination of the
frame, and their products with the subframe form an invertible matrix. The last condition makes the
columns linearly independent. The predicate does not require them to span $`y V_- \cap I^{\perp}`;
{forward}`IsBesselNegativeFrame.besselFrameVolumeRatio_eq` uses only the three conditions. -/
structure IsBesselNegativeFrame (hi : i ≤ r) (γ y : G)
    (ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ) : Prop where
  /-- The columns of $`y^{-1} \omega` lie in $`V_-`. -/
  splitGram_mul : J * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)
  /-- The columns of {lean}`ω` are orthogonal to every vector $`f x = \gamma f x'` of $`A`. -/
  orthogonal : ∀ x x' : Fin (r + 1) → ℂ, x (Fin.last r) = 0 →
    (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id besselFrame *ᵥ x =
      γ.val.val.submatrix id besselFrame *ᵥ x' →
    (ωᴴ * J).submatrix id besselFrame *ᵥ x = 0
  /-- The products of the columns of {lean}`ω` with the subframe form an invertible matrix. -/
  det_ne_zero : ((ωᴴ * J).submatrix id (besselFrame ∘ besselSubframe hi)).det ≠ 0

/-- The $`-1` eigenspace $`V_-` of {name}`J` is spanned by the columns of $`(1 - J) f`: a matrix
{lean}`W` with $`J W = -W` is $`(1 - J) f c` for some matrix $`c`. -/
lemma exists_eq_one_sub_splitGram_mul_submatrix {m : Type*} {W : Matrix (BesselIndex r κ) m ℂ}
    (hW : J * W = -W) :
    ∃ c : Matrix (Fin (r + 1)) m ℂ, W = (1 - J) * ((1 : Matrix (BesselIndex r κ)
      (BesselIndex r κ) ℂ).submatrix id besselFrame * c) := by
  -- The entries of `W` at `e*_a` are minus those at `e_a`, those at `X₀` vanish.
  have h (k : BesselIndex r κ) (l : m) := congrFun (congrFun hW k) l
  refine ⟨of fun a l ↦ Fin.lastCases (W (BesselIndex.z r κ) l / 2) (fun b ↦ W (.inl b) l) a, ?_⟩
  ext k l
  obtain b | (k | u) | b := k
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc]
  · have hk : W (.inr (.inl (.inl k))) l = -W (.inr (.inl (.inl k))) l := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
        h (.inr (.inl (.inl k))) l
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, self_eq_neg.1 hk]
  · cases u
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc,
      one_add_one_eq_two, mul_div_cancel₀]
  · have hb : W (.inr (.inr b)) l = -W (.inl b) l := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h (.inl b) l
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc, hb]

/-- *The products of {lean}`ω` with a frame $`g f`.* Let {lean}`y` be an isometry of {name}`J` and
let $`y^{-1} \omega = (1 - J) f c`. Then the products $`\omega^{\mathsf{H}} J g f` of the columns of
{lean}`ω` with the frame $`g f` are {lean}`-cᴴ` times the matrix
$`f^{\mathsf{H}} (1 - J) y^{-1} g f`. -/
theorem conjTranspose_mul_splitGram_mul_submatrix_besselFrame {m : Type*} {y : G}
    {ω : Matrix (BesselIndex r κ) m ℂ} {c : Matrix (Fin (r + 1)) m ℂ}
    (hc : y⁻¹.val.val * ω = (1 - J) * ((1 : Matrix (BesselIndex r κ)
      (BesselIndex r κ) ℂ).submatrix id besselFrame * c))
    (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
    (ωᴴ * J * g).submatrix id besselFrame =
      -cᴴ * ((1 - J) * y⁻¹.val.val * g).submatrix besselFrame besselFrame := by
  have hJ : (splitGram r (middleGram (κ := κ) (1 : ℂ))).IsHermitian :=
    isHermitian_hyperbolicGram (isHermitian_middleGram (star_one ℂ))
  have hyJ : (y.val.val)ᴴ * J = J * y⁻¹.val.val := by
    rw [← star_eq_conjTranspose]
    exact (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf y.property).symm
  have hyY : y.val.val * y⁻¹.val.val = 1 := by simp
  have hω : ω = y.val.val * (y⁻¹.val.val * ω) := by
    rw [← Matrix.mul_assoc, hyY, Matrix.one_mul]
  -- `(1 - J) J = -(1 - J)`, since `J * J = 1`.
  have h1J (M : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
      (1 - J) * (J * M) = -((1 - J) * M) := by
    rw [← Matrix.mul_assoc, Matrix.sub_mul, splitGram_middleGram_one_mul_self, Matrix.one_mul,
      ← neg_sub, Matrix.neg_mul]
  set F : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
    (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id besselFrame with hF
  have hFmul (M : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
      Fᴴ * M = M.submatrix besselFrame id := by
    rw [hF, conjTranspose_submatrix, conjTranspose_one]
    simpa using one_submatrix_mul besselFrame (Equiv.refl _) M
  calc (ωᴴ * J * g).submatrix id besselFrame
      = (-cᴴ * (Fᴴ * ((1 - J) * y⁻¹.val.val * g))).submatrix id besselFrame := by
        congr 1
        rw [hω, conjTranspose_mul, Matrix.mul_assoc _ (y.val.val)ᴴ, hyJ, hc]
        simp [Matrix.mul_assoc, hJ.eq, h1J]
    _ = -cᴴ * ((1 - J) * y⁻¹.val.val * g).submatrix besselFrame besselFrame := by
        rw [submatrix_mul _ _ id id besselFrame Function.bijective_id, hFmul]
        simp

/-- *The volume ratio modulo the shared vectors.* Let $`\gamma, y` be isometries of {name}`J`, let
norm-one pairs occur for {lean}`γ` from {lean}`j` and let {lean}`min r j ≤ i`. Let the columns of
{lean}`ω` be vectors of $`y V_- \cap I^{\perp}` adapted to the subframe $`e_0, \ldots, e_{i-1}, z`
({name}`IsBesselNegativeFrame`). Then the volume ratio {lean}`besselFrameVolumeRatio γ y` is the
modulus of the determinant of the products of {lean}`ω` with
$`\gamma e_0, \ldots, \gamma e_{i-1}, \gamma z`, divided by that of the products of {lean}`ω` with
$`e_0, \ldots, e_{i-1}, z`. -/
theorem IsBesselNegativeFrame.besselFrameVolumeRatio_eq {hi : i ≤ r} {j : ℕ} {γ y : G}
    {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ} (hω : IsBesselNegativeFrame hi γ y ω)
    (hγ : BesselNormOnePairOccursFrom j γ.val.val) (hij : min r j ≤ i) :
    besselFrameVolumeRatio γ y =
      ‖((ωᴴ * J * γ.val.val).submatrix id (besselFrame ∘ besselSubframe hi)).det‖ /
        ‖((ωᴴ * J).submatrix id (besselFrame ∘ besselSubframe hi)).det‖ := by
  -- `Q g` holds the products of the frame `g f` with the basis `y (1 - J) f` of `y V₋`, and
  -- `N = (Q 1)⁻¹ Q γ` writes the projection of `γ f` in the basis given by the projection of `f`.
  -- The products of `ω` with any `g f` factor through `Q g`, and the shared vectors reduce
  -- `det N` to a determinant on the subframe.
  have hvol := besselFrameVolume_pos y
  rw [besselFrameVolume_def, norm_pos_iff] at hvol
  rw [besselFrameVolumeRatio_eq_norm_det_div, besselFrameVolume_def]
  obtain ⟨hV, horth, hdet⟩ := hω
  obtain ⟨c, hc⟩ := exists_eq_one_sub_splitGram_mul_submatrix hV
  have h_key := conjTranspose_mul_splitGram_mul_submatrix_besselFrame hc
  generalize y⁻¹.val.val = Y at *
  generalize γ.val.val = Γ at *
  set F : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
    (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id besselFrame with hF
  set e := besselSubframe hi
  let Q (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    ((1 - J) * Y * g).submatrix besselFrame besselFrame
  have hQ1 : IsUnit (Q 1).det := by simpa [Q] using hvol.isUnit
  -- `A` holds the products of `ω` with the frame, `D` those with the subframe.
  set A := (ωᴴ * J).submatrix id besselFrame with hA_def
  have hA : A = -cᴴ * Q 1 := by simpa [Q] using h_key 1
  have hsub {m k : Type} [Fintype k] (X : Matrix m k ℂ) (M : Matrix k (Fin (r + 1)) ℂ) :
      (X * M).submatrix id e = X * M.submatrix id e := by
    rw [submatrix_mul _ _ id id e Function.bijective_id, submatrix_id_id]
  set D := A.submatrix id e with hD_def
  have hD : IsUnit D.det := by simpa [hD_def, hA_def, isUnit_iff_ne_zero] using hdet
  set N := (Q 1)⁻¹ * Q Γ
  have h_num : (ωᴴ * J * Γ).submatrix id (besselFrame ∘ e) = A * N.submatrix id e := by
    have h := congrArg (·.submatrix id e) (h_key Γ)
    simp only [submatrix_submatrix, Function.comp_id] at h
    rw [h, hA, hsub (-cᴴ) (Q Γ), Matrix.mul_assoc, ← hsub (Q 1) N,
      mul_nonsing_inv_cancel_left _ _ hQ1]
  have hq : (D⁻¹ * A).submatrix id e = 1 := by
    rw [hsub D⁻¹ A, ← hD_def, nonsing_inv_mul _ hD]
  -- `Q Γ x'` and `Q 1 x` are the products of `γ f x' = f x` with `y (1 - J) f`.
  have hN {x x' : Fin (r + 1) → ℂ} (hshare : F *ᵥ x = Γ.submatrix id besselFrame *ᵥ x') :
      N *ᵥ x' = x := by
    have hQ (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
        Q g = ((1 - J) * Y).submatrix besselFrame id * g.submatrix id besselFrame :=
      submatrix_mul _ _ _ id _ Function.bijective_id
    have hQx : Q Γ *ᵥ x' = Q 1 *ᵥ x := by simp [hQ, ← mulVec_mulVec, ← hshare, hF]
    simpa [N, nonsing_inv_mul _ hQ1] using congrArg ((Q 1)⁻¹ *ᵥ ·) hQx
  have h_det := norm_det_eq_norm_det_mul_submatrix (N := N) hq fun b hb ↦ by
    obtain ⟨x, x', hshare, hxlast, hnorm, hx'b, habove⟩ :=
      hγ.exists_mulVec_eq_of_notMem_range_besselSubframe hij hb
    exact ⟨x, x', hN hshare, by rw [← mulVec_mulVec, horth x x' hxlast hshare, mulVec_zero],
      hnorm, hx'b, habove⟩
  have hD' : (ωᴴ * J).submatrix id (besselFrame ∘ e) = D := by
    rw [hD_def, hA_def, submatrix_submatrix, Function.comp_id]
  calc _ = ‖(Q Γ).det‖ / ‖(Q 1).det‖ := by simp [Q]
    _ = ‖N.det‖ := by simp [N, det_mul, det_nonsing_inv, div_eq_inv_mul]
    _ = _ := h_det
    _ = _ := by
      rw [h_num, hD']
      simp [Matrix.mul_assoc, det_nonsing_inv, div_eq_inv_mul]

end TauCeti
