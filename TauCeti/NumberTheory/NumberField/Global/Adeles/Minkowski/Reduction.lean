/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Second
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Int.Log
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.BigOperators.ZPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduction theory for $`\operatorname{GL}_n` over the adeles

Let $`K` be a number field of degree $`d = [K : \mathbb{Q}]`, $`\iota` a finite type and, for
$`x \in \mathbb{Z}^{\iota}`, let $`D(x) = \operatorname{diag}(2_{\infty}^x i)`
({name}`Matrix.GeneralLinearGroup.diagonal` of the powers of
{name}`TauCeti.GlobalNumberFields.twoInf`), the diagonal matrix with entries $`2^x i` at the
infinite places and $`1` at the finite places. There are a compact set
$`M \subseteq \operatorname{GL}_{\iota}(\mathbb{A}_K)` and an integer $`c` such that every
$`y \in \operatorname{GL}_{\iota}(\mathbb{A}_K)` has a _profile_ $`x \in \mathbb{Z}^{\iota}` and a
rational basis $`Y \in \operatorname{GL}_{\iota}(K)` with $`y^{-1} Y D(x)^{-1} \in M`, and
$`\sum_i x(i) \le c` whenever $`|\det y|_{\mathbb{A}} \ge 1`
({forward}`Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem`).

The basis is the dyadic form of Minkowski's second theorem over the adeles
({name}`Matrix.GeneralLinearGroup.exists_frameLength_le_two_zpow`): the columns of $`Y` lie in
$`K^n \cap y_f \hat{O}^n` and the $`j`-th has length at most $`2^x j`, so every entry of
$`y^{-1} Y D(x)^{-1}` has absolute value at most $`1` at the infinite places and is integral at the
finite places, while $`|\det y|_{\mathbb{A}} \cdot (2^d)^{\sum_j x(j)}` is bounded. By the product
formula the idele norm of $`\det (y^{-1} Y D(x)^{-1})` is then bounded below. The set $`M` of
invertible matrices with entries in a compact set of adeles and determinant of idele norm at least a
positive constant is compact
({forward}`Matrix.GeneralLinearGroup.isCompact_setOf_mem_and_le_ideleNorm_det`): the inverse is the
adjugate divided by the determinant, and the determinants range over a compact set of ideles
({forward}`TauCeti.GlobalNumberFields.isCompact_setOf_mem_and_le_ideleNorm`). The last fact is
Minkowski's first theorem in rank one: for $`a` in a compact set $`C` of adeles with
$`|a|_{\mathbb{A}} \ge c > 0`, some fixed power $`2_{\infty}^N` makes $`a 2_{\infty}^N b` a nonzero
element $`\xi \in K` for some $`b` in the unit box, and $`\xi` ranges over the finite set of
elements of $`K` in the compact set $`C \cdot 2_{\infty}^N \cdot \operatorname{box}`, so
$`a^{-1} = 2_{\infty}^N b \xi^{-1}` ranges over a compact set.

## Main results

* {forward}`TauCeti.GlobalNumberFields.exists_mem_closedAdeleBox_mul_twoInf_zpow_mul_eq_algebraMap`:
  Minkowski's first theorem in rank one; if $`|a|_{\mathbb{A}} \cdot (2^d)^N` exceeds the Minkowski
  bound, then $`a 2_{\infty}^N b` is a nonzero element of $`K` for some $`b` in the closed unit box.
* {forward}`TauCeti.GlobalNumberFields.isCompact_setOf_mem_and_le_ideleNorm`: the ideles in a
  compact set of adeles with idele norm at least $`c > 0` form a compact set.
* {forward}`Matrix.GeneralLinearGroup.isCompact_setOf_mem_and_le_ideleNorm_det`: the same for
  invertible adelic matrices and the idele norm of the determinant.
* {forward}`Matrix.GeneralLinearGroup.coe_ideleNorm_det_diagGL_twoInf_zpow`:
  $`|\det D(x)|_{\mathbb{A}} = (2^d)^{\sum_i x(i)}`.
* {forward}`Matrix.GeneralLinearGroup.coe_inv_mul_map_mul_inv_diagGL_twoInf_zpow_apply`: the
  $`(i, j)` entry of $`y^{-1} Y D(x)^{-1}` is $`2_{\infty}^{-x j}` times the $`i`-th coordinate of
  $`y^{-1} Y_j`.
* {forward}`Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem`:
  reduction theory by dyadic profiles.
* {forward}`Matrix.GeneralLinearGroup.frameLength_prodEquiv_symm_diagGL_sq`: the squared frame
  length at the adelic matrix with diagonal infinite part
  {forward_lean (ns := Matrix.GeneralLinearGroup)}`diag d`.
* {forward}`Matrix.GeneralLinearGroup.det_prodEquiv_symm_diagGL`: the determinant of the adelic
  matrix with infinite part $`\operatorname{diag}((\delta i)_{\infty})` and finite part $`a`, for
  ideles $`\delta i` with finite part $`1`.

## Attribution

{forward}`Matrix.GeneralLinearGroup.frameLength_prodEquiv_symm_diagGL_sq` is adapted from
the source's frame-length lemma for adelic matrices in
[grh/src/New/Spanning/RemainingTerms/SiegelLemma.lean][SiegelLemma] of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the infinite part is an arbitrary matrix $`r(v)` at each place
of a CM field; here it is diagonal, over any number field.

## References

* A. Borel, _Some finiteness properties of adele groups over number fields_, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5 (reduction theory of adele groups).
* Ported from the source's rank-one Minkowski lemma,
  its compactness lemma for ideles, its determinant version and
  its lemma on profile bases in
  [src/Lib/Adelic/Reduction/FiniteVolume.lean][FiniteVolume] of
  https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0; descended from
  https://github.com/lsernau/grh-lean), stated there for CM fields over the ring
  $`\mathbb{C}^f \times \mathbb{A}_f`. Here they hold for every number field, over $`\mathbb{A}_K`,
  with the reduced basis of {name}`Matrix.GeneralLinearGroup.exists_frameLength_le_two_zpow`.

[SiegelLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/SiegelLemma.lean
[FiniteVolume]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Reduction/FiniteVolume.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

noncomputable section

open IsDedekindDomain Module NumberField Matrix Set
open scoped NumberField.AdeleRing NNReal Pointwise

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- *Minkowski's first theorem in rank one, scaled by a power of $`2_{\infty}`.* If an idele
{lean}`a` and $`N \in \mathbb{Z}` satisfy
$`2^r \sqrt{|\operatorname{disc} K|} < |a|_{\mathbb{A}} \cdot (2^{[K : \mathbb{Q}]})^N`, where $`r`
is the number of infinite places, then there are $`b` in the closed unit adele box and a nonzero
$`\xi \in K` with $`a \cdot 2_{\infty}^N \cdot b = \xi`. -/
theorem exists_mem_closedAdeleBox_mul_twoInf_zpow_mul_eq_algebraMap (a : 𝔸[K]ˣ) {N : ℤ}
    (h : 2 ^ Fintype.card (InfinitePlace K) * √|(discr K : ℝ)| <
      ((ideleNorm a : ℝ≥0) : ℝ) * ((2 : ℝ) ^ finrank ℚ K) ^ N) :
    ∃ b ∈ closedAdeleBox K 1, ∃ ξ : K, ξ ≠ 0 ∧
      (a : 𝔸[K]) * ((twoInf K ^ N : 𝔸[K]ˣ) : 𝔸[K]) * b = algebraMap K 𝔸[K] ξ := by
  -- the `1 × 1` matrix `a 2_∞ ^ N` has determinant of idele norm `|a|_𝔸 · (2 ^ [K : ℚ]) ^ N`
  have hnorm : ((ideleNorm (GeneralLinearGroup.det
      (GeneralLinearGroup.diagonal fun _ : Unit ↦ a * twoInf K ^ N)) : ℝ≥0) : ℝ) =
      ((ideleNorm a : ℝ≥0) : ℝ) * ((2 : ℝ) ^ finrank ℚ K) ^ N := by
    rw [det_diagGL, Fintype.prod_unique, map_mul, Units.val_mul, NNReal.coe_mul,
      coe_ideleNorm_twoInf_zpow]
  -- Minkowski's first theorem for `a 2_∞ ^ N` gives `0 ≠ ξ ∈ K` with `(a 2_∞ ^ N)⁻¹ ξ` in the
  -- open unit box
  obtain ⟨ξ, hξ0, hξ⟩ := Matrix.GeneralLinearGroup.exists_ne_zero_inv_mulVec_mem
    (GeneralLinearGroup.diagonal fun _ : Unit ↦ a * twoInf K ^ N) (by
      rw [← NNReal.coe_lt_coe, hnorm]
      push_cast [Fintype.card_unit, pow_one, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
      exact h)
  refine ⟨(((a * twoInf K ^ N)⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) * algebraMap K 𝔸[K] (ξ ()), ?_, ξ (),
    fun h ↦ hξ0 (funext fun u ↦ by rwa [Subsingleton.elim u ()]), ?_⟩
  · have h := mem_univ_pi.1 hξ ()
    rw [← map_inv, GeneralLinearGroup.coe_diagonal_apply, mulVec_diagonal, Function.comp_apply] at h
    exact adeleBox_subset_closedAdeleBox 1 h
  · rw [← Units.val_mul, Units.mul_inv_cancel_left]

/-- *Ideles in a compact set of adeles with norm bounded below form a compact set.* For a compact
set {lean}`C` of adeles of a number field and $`c > 0`, the ideles $`a \in C` with
$`|a|_{\mathbb{A}} \ge c` form a compact subset of the idele group. -/
theorem isCompact_setOf_mem_and_le_ideleNorm {C : Set 𝔸[K]} (hC : IsCompact C) {c : ℝ}
    (hc : 0 < c) :
    IsCompact {a : 𝔸[K]ˣ | (a : 𝔸[K]) ∈ C ∧ c ≤ ((ideleNorm a : ℝ≥0) : ℝ)} := by
  set B := closedAdeleBox K 1
  -- a power `t = 2_∞ ^ N` scales the norm of every such `a` above the bound of Minkowski's
  -- first theorem in rank one
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 ^ Fintype.card (InfinitePlace K) * √|(discr K : ℝ)|) / c <
      ((2 : ℝ) ^ finrank ℚ K) ^ N :=
    pow_unbounded_of_one_lt _ (one_lt_pow₀ one_lt_two finrank_pos.ne')
  set t : 𝔸[K]ˣ := twoInf K ^ (N : ℤ) with ht
  have hB : IsCompact B := isCompact_closedAdeleBox K 1
  -- the elements `ξ = a t b` of `K` with `a ∈ C`, `b ∈ B` form a finite set `F`
  have hF := finite_preimage_algebraMap_of_isCompact
    ((hC.image (f := fun a ↦ a * (t : 𝔸[K])) (by fun_prop)).mul hB)
  -- so the inverses `a⁻¹ = t b ξ⁻¹` lie in a compact set
  have hinv : IsCompact ((fun b ↦ MulOpposite.op ((t : 𝔸[K]) * b)) ''
      (B * (fun ξ ↦ algebraMap K 𝔸[K] ξ⁻¹) '' (algebraMap K 𝔸[K] ⁻¹'
        ((fun a ↦ a * (t : 𝔸[K])) '' C * B)))) :=
    (hB.mul (hF.image _).isCompact).image (by fun_prop)
  -- our set is the closed set `Units.val ⁻¹' C ∩ {a | c ≤ |a|_𝔸}`, written as a set-builder; it
  -- lies in the compact preimage under `embedProduct` of `C ×ˢ hinv`
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage (hC.prod hinv)).of_isClosed_subset
    ((hC.isClosed.preimage Units.continuous_val).inter (isClosed_le continuous_const
      (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleNorm)))) ?_
  rintro a ⟨ha, hca⟩
  obtain ⟨b, hb, ξ, hξ0, hab⟩ :=
    exists_mem_closedAdeleBox_mul_twoInf_zpow_mul_eq_algebraMap a (N := N) (by
      rw [zpow_natCast]
      calc _ = c * ((2 ^ Fintype.card (InfinitePlace K) * √|(discr K : ℝ)|) / c) := by
            field_simp
        _ < c * ((2 : ℝ) ^ finrank ℚ K) ^ N := by gcongr
        _ ≤ _ := by gcongr)
  rw [← ht] at hab
  have hainv : ((a⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) = t * (b * algebraMap K 𝔸[K] ξ⁻¹) :=
    Units.inv_eq_of_mul_eq_one_right (by
      simp only [← mul_assoc, hab, ← map_mul, mul_inv_cancel₀ hξ0, map_one])
  -- `ξ = a t b` lies in the finite set `F`
  have hξ : ξ ∈ algebraMap K 𝔸[K] ⁻¹' ((fun a ↦ a * (t : 𝔸[K])) '' C * B) := by
    rw [mem_preimage, ← hab]
    exact mul_mem_mul (mem_image_of_mem _ ha) hb
  -- `embedProduct a = (a, op a⁻¹)`, with `a⁻¹ = t (b ξ⁻¹)`
  rw [mem_preimage, Units.embedProduct_apply, mem_prod, hainv]
  exact ⟨ha, mem_image_of_mem _ (mul_mem_mul hb (mem_image_of_mem _ hξ))⟩

end TauCeti.GlobalNumberFields

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Invertible adelic matrices in a compact set with determinant bounded below form a compact set.*
For a compact set {lean}`M` of $`\iota \times \iota` matrices over the adeles of a number field and
$`c > 0`, the invertible matrices $`A \in M` with $`|\det A|_{\mathbb{A}} \ge c` form a compact
subset of $`\operatorname{GL}_{\iota}(\mathbb{A}_K)`. -/
theorem isCompact_setOf_mem_and_le_ideleNorm_det {M : Set (Matrix ι ι 𝔸[K])} (hM : IsCompact M)
    {c : ℝ} (hc : 0 < c) :
    IsCompact {A : GL ι 𝔸[K] | (A : Matrix ι ι 𝔸[K]) ∈ M ∧
      c ≤ ((ideleNorm (det A) : ℝ≥0) : ℝ)} := by
  -- the determinants form a compact set of ideles, and `A⁻¹` is `(det A)⁻¹ • adjugate A`; our set
  -- is the closed set `Units.val ⁻¹' M ∩ {A | c ≤ |det A|_𝔸}`, written as a set-builder
  have hdet := isCompact_setOf_mem_and_le_ideleNorm (hM.image (f := Matrix.det) (by fun_prop)) hc
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hM.prod hdet).image (f := fun p : Matrix ι ι 𝔸[K] × 𝔸[K]ˣ ↦
      (p.1, MulOpposite.op (((p.2⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) • p.1.adjugate)))
        (by fun_prop))).of_isClosed_subset
    ((hM.isClosed.preimage Units.continuous_val).inter (isClosed_le continuous_const
      (NNReal.continuous_coe.comp (Units.continuous_val.comp
        (continuous_ideleNorm.comp GeneralLinearGroup.continuous_det))))) ?_
  rintro A ⟨hA, hcA⟩
  have hinv : ((A⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) =
      (((det A)⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) • (A : Matrix ι ι 𝔸[K]).adjugate := by
    rw [coe_units_inv, inv_def, ← val_det_apply, Ring.inverse_unit]
  have hdetA : ((det A : 𝔸[K]ˣ) : 𝔸[K]) ∈ Matrix.det '' M := by
    rw [val_det_apply]
    exact mem_image_of_mem _ hA
  -- `embedProduct A = (A, op A⁻¹)`, the image of the pair `(A, det A)`
  rw [mem_preimage, Units.embedProduct_apply, hinv]
  refine mem_image_of_mem _ (mk_mem_prod hA ?_)
  exact ⟨hdetA, hcA⟩

/-- The dyadic diagonal matrix $`D(x) = \operatorname{diag}(2_{\infty}^x i)` has determinant of
idele norm $`|\det D(x)|_{\mathbb{A}} = (2^{[K : \mathbb{Q}]})^{\sum_i x(i)}`. -/
theorem coe_ideleNorm_det_diagGL_twoInf_zpow (x : ι → ℤ) :
    ((ideleNorm (det (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)) : ℝ≥0) : ℝ) =
      ((2 : ℝ) ^ finrank ℚ K) ^ ∑ i, x i := by
  rw [det_diagGL, Finset.prod_zpow_eq_zpow_sum, coe_ideleNorm_twoInf_zpow]

/-- The $`(i, j)` entry of $`y^{-1} Y D(x)^{-1}`, for $`D(x) = \operatorname{diag}(2_{\infty}^x i)`,
is the {lean}`i`-th coordinate of $`y^{-1}` applied to the column $`Y_j`, multiplied by
$`2_{\infty}^{-x j}`. -/
theorem coe_inv_mul_map_mul_inv_diagGL_twoInf_zpow_apply (y : GL ι 𝔸[K]) (Y : GL ι K)
    (x : ι → ℤ) (i j : ι) :
    ((y⁻¹ * map (algebraMap K 𝔸[K]) Y * (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹ :
      GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j =
      ((twoInf K ^ (-x j) : 𝔸[K]ˣ) : 𝔸[K]) *
        ((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ (Y : Matrix ι ι K).col j)) i := by
  have hmapcol : ((map (algebraMap K 𝔸[K]) Y : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]).col j =
      algebraMap K 𝔸[K] ∘ (Y : Matrix ι ι K).col j :=
    funext fun k ↦ by simp only [col_apply, GeneralLinearGroup.map_apply, Function.comp_apply]
  -- column `j` of `y⁻¹ Y` is `y⁻¹` applied to the column `Y_j`
  have hmul : ((y⁻¹ * map (algebraMap K 𝔸[K]) Y : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j =
      ((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ (Y : Matrix ι ι K).col j)) i := by
    rw [Units.val_mul, ← col_apply (_ * _), col_mul_eq_mulVec_col, hmapcol]
  -- `D(x)⁻¹` is the diagonal matrix with entries `2_∞ ^ (-x j)`
  have hD : (((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹ : GL ι 𝔸[K]) : Matrix ι ι
      𝔸[K]) =
      diagonal fun j ↦ ((twoInf K ^ (-x j) : 𝔸[K]ˣ) : 𝔸[K]) := by
    rw [← map_inv, GeneralLinearGroup.coe_diagonal_apply]
    simp only [Pi.inv_apply, _root_.zpow_neg]
  -- the right diagonal factor scales column `j`
  rw [Units.val_mul, hD, mul_diagonal, hmul, mul_comm]

/-- *Reduction theory for $`\operatorname{GL}_n` over the adeles, by dyadic profiles.* For a number
field {lean}`K` and a finite type {lean}`ι`, there are a compact set
$`M \subseteq \operatorname{GL}_{\iota}(\mathbb{A}_K)` and an integer $`c` such that every
$`y \in \operatorname{GL}_{\iota}(\mathbb{A}_K)` has a profile $`x \in \mathbb{Z}^{\iota}` and a
rational basis $`Y \in \operatorname{GL}_{\iota}(K)` with $`y^{-1} Y D(x)^{-1} \in M`, where $`D(x)`
is the diagonal matrix with entries $`2_{\infty}^x i`; moreover $`\sum_i x(i) \le c` whenever
$`|\det y|_{\mathbb{A}} \ge 1`. -/
theorem exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem :
    ∃ (M : Set (GL ι 𝔸[K])) (c : ℤ), IsCompact M ∧
      ∀ y : GL ι 𝔸[K], ∃ (x : ι → ℤ) (Y : GL ι K),
        y⁻¹ * map (algebraMap K 𝔸[K]) Y * (GeneralLinearGroup.diagonal fun i ↦
            twoInf K ^ x i)⁻¹ ∈ M ∧
          (1 ≤ ((ideleNorm (det y) : ℝ≥0) : ℝ) → ∑ i, x i ≤ c) := by
  set d := finrank ℚ K
  set C : ℝ := max ((2 * √(Fintype.card (InfinitePlace K) * Fintype.card ι)) ^
    (d * Fintype.card ι) * √|(NumberField.discr K : ℝ)| ^ Fintype.card ι) 1
  have hC : 0 < C := lt_max_of_lt_right one_pos
  refine ⟨{A | (A : Matrix ι ι 𝔸[K]) ∈ (closedAdeleBox K 1).matrix ∧
      C⁻¹ ≤ ((ideleNorm (det A) : ℝ≥0) : ℝ)}, Int.log (2 ^ d) C,
    isCompact_setOf_mem_and_le_ideleNorm_det (isCompact_closedAdeleBox K 1).matrix (inv_pos.2 hC),
    fun y ↦ ?_⟩
  obtain ⟨Y, x, hcol, hlen, hvol⟩ := exists_frameLength_le_two_zpow y
  -- `C` is the maximum of `1` and the bound of `exists_frameLength_le_two_zpow`, and `d = [K : ℚ]`
  replace hvol : ((ideleNorm (det y) : ℝ≥0) : ℝ) * ((2 : ℝ) ^ d) ^ ∑ j, x j ≤ C :=
    hvol.trans (le_max_left _ 1)
  have hy : 0 < ((ideleNorm (det y) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))
  refine ⟨x, Y, ⟨fun i j ↦ ?_, ?_⟩, fun h1 ↦ ?_⟩
  · -- the `(i, j)` entry is the `i`-th coordinate of `y⁻¹ Y_j`, scaled by `2_∞ ^ (-x j)`
    rw [coe_inv_mul_map_mul_inv_diagGL_twoInf_zpow_apply]
    refine mem_closedAdeleBox.2 ⟨fun w ↦ ?_, ?_⟩
    · rw [norm_fst_twoInf_zpow_mul_apply, _root_.zpow_neg, inv_mul_le_iff₀ (by positivity),
        NNReal.coe_one, mul_one]
      exact (norm_apply_le_frameLength y _ i w).trans (hlen j)
    · rw [snd_twoInf_zpow_mul]
      exact (mem_frameLattice_map_snd_iff y).1 (hcol j) i
  · -- by the product formula, `|det (y⁻¹ Y D(x)⁻¹)|_𝔸 = (|det y|_𝔸 · (2 ^ d) ^ ∑ j, x j)⁻¹`
    have hY : ideleNorm (det (map (algebraMap K 𝔸[K]) Y)) = 1 := by
      rw [GeneralLinearGroup.map_det]
      exact ideleNorm_unitEmbedding (det Y)
    have hdet : ((ideleNorm (det (y⁻¹ * map (algebraMap K 𝔸[K]) Y *
        (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹)) : ℝ≥0) : ℝ) =
        (((ideleNorm (det y) : ℝ≥0) : ℝ) * ((2 : ℝ) ^ d) ^ ∑ j, x j)⁻¹ := by
      simp only [d, map_mul, map_inv, hY, mul_one, Units.val_mul, Units.val_inv_eq_inv_val,
        NNReal.coe_mul, NNReal.coe_inv, coe_ideleNorm_det_diagGL_twoInf_zpow, mul_inv]
    rw [hdet]
    exact inv_anti₀ (by positivity) hvol
  · have h2 : ((2 ^ d : ℕ) : ℝ) ^ ∑ j, x j ≤ C := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hvol.trans' (le_mul_of_one_le_left (by positivity) h1)
    exact (Int.zpow_le_iff_le_log (Nat.one_lt_two_pow finrank_pos.ne') hC).1 h2

/-- At the adelic matrix with infinite part {forward_lean}`diag d` and finite part {lean}`a`, the
squared length of $`c \in K^{\iota}` is
{lean}`∑ i, ∑ w : InfinitePlace K, w (c i) ^ 2 / ‖(d i : InfiniteAdeleRing K) w‖ ^ 2`. -/
theorem frameLength_prodEquiv_symm_diagGL_sq (d : ι → (InfiniteAdeleRing K)ˣ) (a : GL ι 𝔸ᶠ[K])
    (c : ι → K) :
    GeneralLinearGroup.frameLength
        ((GeneralLinearGroup.prodEquiv ι _ _).symm (GeneralLinearGroup.diagonal d, a) :
          GL ι 𝔸[K]) c ^ 2 =
      ∑ i, ∑ w : InfinitePlace K, w (c i) ^ 2 / ‖(d i : InfiniteAdeleRing K) w‖ ^ 2 := by
  set g : GL ι 𝔸[K] :=
    (GeneralLinearGroup.prodEquiv ι _ _).symm (GeneralLinearGroup.diagonal d, a)
  rw [GeneralLinearGroup.frameLength_def, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  have hM : (↑g⁻¹ : Matrix ι ι 𝔸[K]).map (RingHom.fst _ _) =
      diagonal fun i ↦ (((d i)⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) := by
    rw [← GeneralLinearGroup.coe_diagonal_apply, ← Pi.inv_def, map_inv]
    simp only [g, ← map_inv, Prod.inv_mk, GeneralLinearGroup.val_prodEquiv_symm_apply]
    -- `(prodRingEquiv _ _).symm` followed by `map (RingHom.fst _ _)` is `Prod.fst` entrywise by
    -- definition; `apply_symm_apply` does not apply without extra type ascriptions.
    rfl
  have hcoord := RingHom.map_mulVec (RingHom.fst _ _) (↑g⁻¹ : Matrix ι ι 𝔸[K])
    (algebraMap K 𝔸[K] ∘ c) i
  rw [hM, mulVec_diagonal, RingHom.coe_fst] at hcoord
  have hinv : (((d i)⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w =
      ((d i : InfiniteAdeleRing K) w)⁻¹ := by
    exact (Units.coe_map_inv (Pi.evalMonoidHom _ w) (d i)).symm.trans (Units.val_inv_eq_inv_val _)
  rw [hcoord, Function.comp_apply, Function.comp_apply, AdeleRing.algebraMap_fst_def,
    InfiniteAdeleRing.mul_apply, InfiniteAdeleRing.algebraMap_apply, hinv, ← div_eq_inv_mul,
    norm_div, div_pow]
  exact congrArg (· ^ 2 / _) (AbsoluteValue.Completion.norm_coe _)

/-- The determinant of the adelic matrix with infinite part
$`\operatorname{diag}((\delta i)_{\infty})` and finite part {lean}`a`, for ideles $`\delta i` with
finite part $`1`, is {lean}`∏ i, δ i` times {lean}`det a`. -/
theorem det_prodEquiv_symm_diagGL (δ : ι → IdeleGroup (𝓞 K) K)
    (hδ : ∀ i, (δ i : 𝔸[K]).2 = 1) (a : GL ι 𝔸ᶠ[K]) :
    GeneralLinearGroup.det ((GeneralLinearGroup.prodEquiv ι _ _).symm
        (GeneralLinearGroup.diagonal fun i ↦
          (Units.map (MonoidHom.fst _ _) (δ i) : (InfiniteAdeleRing K)ˣ), a) :
          GL ι 𝔸[K]) =
      (∏ i, δ i) * IdeleGroup.ofFiniteIdele (𝓞 K) K (GeneralLinearGroup.det a) := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_prodEquiv_symm_apply,
    det_prodRingEquiv_symm]
  refine Prod.ext ?_ ?_
  -- `Units.map (MonoidHom.fst _ _)` is `Prod.fst` on the underlying adeles.
  · simp only [GeneralLinearGroup.coe_diagonal_apply, Units.coe_map, det_diagonal, Units.val_mul,
      Units.coe_prod, IdeleGroup.coe_ofFiniteIdele, val_det_apply, Prod.fst_mul, Prod.fst_prod,
      mul_one]
    rw [MonoidHom.coe_fst]
  · simp [Units.coe_prod, Prod.snd_prod, hδ, GeneralLinearGroup.val_det_apply]

end Matrix.GeneralLinearGroup
