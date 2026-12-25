/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Valuation.Pair
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.Order.Preorder.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Row reduction over a valuation pair

Let $`R \subseteq A` be a valuation pair ({name}`Subring.IsValuationPair` $`R`), for instance a
valuation subring of a field, or a product $`\prod_w O(w) \subseteq \prod_w F(w)` of valuation pairs
({name}`Subring.IsValuationPair.pi`). For every vector $`p : \iota \to A` over a finite index type
and every index $`i`, some $`W : \operatorname{GL} \iota R` (acting on $`A^{\iota}` through
{name}`Matrix.GeneralLinearGroup.map` applied to {name}`Subring.subtype` of $`R`) clears every entry
of $`p` except the $`i`-th one. Equivalently, $`p = (V^{-1} p)_i \cdot V e_i` for some
$`V : \operatorname{GL} \iota R`, where $`V e_i` is the $`i`-th column of $`V`.

Since $`W` and $`W^{-1}` have entries in $`R`, the surviving entry $`(W p)_i` generates the same
$`R`-submodule of $`A` as the entries of $`p` together: a vector over a valuation pair reduces to a
single generator times a column of an invertible matrix over $`R`.

Each clearing step uses the valuation-pair condition for two entries $`p(i)` and $`p(j)`. It gives
an idempotent $`e : R`, and the step patches two row operations over $`R` along $`e`
({name}`IsIdempotentElem.cutGL`, {name}`IsIdempotentElem.val_map_mul_cutGL_inv_mul`): one that works
where $`p(i)` divides $`p(j)`, and one that works where $`p(j)` divides $`p(i)`. The resulting
matrix acts only through the two entries involved: it leaves every other entry of every vector
unchanged and fixes every vector vanishing at both. This lets the clearing of one column leave the
columns already reduced untouched, so iterating it over the columns in order of a weight
$`b : \iota \to \alpha` makes every square matrix $`M` over $`A` block triangular for $`b` after
multiplication on the left by some $`W : \operatorname{GL} \iota R`. Transposing, $`M \cdot k` is
block triangular for some $`k : \operatorname{GL} \iota R`: this is the Iwasawa decomposition of
$`\operatorname{GL}_{\iota}(A)` into block triangular matrices times
$`\operatorname{GL}_{\iota}(R)`.

## Main results

* {forward}`Subring.IsValuationPair.exists_mulVec_apply_eq_zero`,
  {forward}`Subring.IsValuationPair.exists_mulVec_eq_zero_on`: clearing one entry, or the entries on
  a set of indices, against a pivot, by a matrix acting only through the indices involved.
* {forward}`Subring.IsValuationPair.exists_mulVec_eq_single`: some $`W : \operatorname{GL} \iota R`
  maps $`p` to a multiple of the $`i`-th basis vector.
* {forward}`Subring.IsValuationPair.exists_eq_smul_col`: some $`V : \operatorname{GL} \iota R`
  satisfies $`p = (V^{-1} p)_i \cdot V e_i`.
* {forward}`Subring.IsValuationPair.exists_blockTriangular_and_eq_zero_off_range`: for an embedding
  $`e : k \hookrightarrow \iota` and a matrix $`y : \operatorname{Matrix}(\iota, k, A)`, some
  $`W : \operatorname{GL} \iota R` makes the rows of $`W \cdot y` indexed by $`e` block triangular
  for a given weight and clears all other rows.
* {forward}`Subring.IsValuationPair.exists_blockTriangular_mul`,
  {forward}`Subring.IsValuationPair.exists_mul_blockTriangular`: some
  $`W : \operatorname{GL} \iota R` makes $`W \cdot M`, and some $`k : \operatorname{GL} \iota R`
  makes $`M \cdot k`, block triangular for a given weight.
* {forward}`Subring.IsValuationPair.exists_mul_apply_mem_and_mul_mul_eq_one`: a matrix $`P` with a
  left inverse over $`A` has $`P \cdot U` primitive (entries in $`R` and a left inverse over $`R`)
  for some $`U : \operatorname{GL} \kappa A`.

## References

* The folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  {url}`https://github.com/lsernau/grh-lean` at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1],
  [Lib/General/LinearAlgebra/HermiteForm.lean][HermiteForm] (the source's Hermite form theorem, the
  source's column-clearing lemma and the source's primitive-matrix lemma).
* J. Tits, _Reductive groups over local fields_, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33 (1979), §3.3.2, for the Iwasawa decomposition.
* N. Bourbaki, _Commutative Algebra_, Chapter VI (valuation rings and finitely generated ideals).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HermiteForm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/HermiteForm.lean
-/

public section

open Matrix Submodule

namespace Subring

variable {A : Type*} [CommRing A] {R : Subring A} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The clearing step: for a pivot $`i \ne j`, some $`W : \operatorname{GL} \iota R` sends the
{lean}`j`-th entry of {lean}`q` to zero. It acts only through the {lean}`i`-th and {lean}`j`-th
entries: it leaves every other entry of every vector unchanged, and it fixes every vector vanishing
at {lean}`i` and at {lean}`j`. -/
theorem IsValuationPair.exists_mulVec_apply_eq_zero (hR : R.IsValuationPair)
    {i j : ι} (hij : i ≠ j) (q : ι → A) :
    ∃ W : GL ι R, (GeneralLinearGroup.map R.subtype W *ᵥ q) j = 0 ∧
      (∀ (p : ι → A) (k : ι), k ≠ i → k ≠ j → (GeneralLinearGroup.map R.subtype W *ᵥ p) k = p k) ∧
      ∀ p : ι → A, p i = 0 → p j = 0 → GeneralLinearGroup.map R.subtype W *ᵥ p = p := by
  obtain ⟨e, he, hle⟩ := isValuationPair_iff.1 hR (q i) (q j)
  obtain ⟨r, hr⟩ := mem_span_singleton.1 (le_sup_left.trans hle (mem_span_singleton_self _))
  obtain ⟨s, hs⟩ := mem_span_singleton.1 (le_sup_right.trans hle (mem_span_singleton_self _))
  rw [Subring.smul_def, smul_eq_mul] at hr hs
  have he' : (e : A) * e = e := congrArg Subtype.val he.eq
  -- `c` subtracts `s` times row `i` from row `j`; `d` swaps rows `i, j`, then subtracts `r` times
  -- row `i` from row `j`.
  let c : GL ι R := TauCeti.transvectionUnit hij.symm (-s)
  let d : GL ι R := TauCeti.transvectionUnit hij.symm (-r) * GeneralLinearGroup.swap R i j
  have hd (p : ι → A) : (GeneralLinearGroup.map R.subtype d).val *ᵥ p =
      Function.update (p ∘ Equiv.swap i j) j (p i - r * p j) := by
    simp only [d, map_mul, Units.val_mul, ← mulVec_mulVec, GeneralLinearGroup.map_swap,
      GeneralLinearGroup.val_swap, swap_mulVec, TauCeti.map_transvectionUnit,
      TauCeti.transvectionUnit_mulVec]
    simp [sub_eq_add_neg]
  have hc (p : ι → A) : (GeneralLinearGroup.map R.subtype c).val *ᵥ p =
      Function.update p j (p j - s * p i) := by
    simp only [c, TauCeti.map_transvectionUnit, TauCeti.transvectionUnit_mulVec]
    simp [sub_eq_add_neg]
  -- the patched matrix is `e • d + (1 - e) • c`
  have hW (p : ι → A) (k : ι) :
      ((GeneralLinearGroup.map R.subtype (c * he.cutGL (c⁻¹ * d))).val *ᵥ p) k =
        e * Function.update (p ∘ Equiv.swap i j) j (p i - r * p j) k +
          (1 - e) * Function.update p j (p j - s * p i) k := by
    rw [he.val_map_mul_cutGL_inv_mul, add_mulVec, smul_mulVec, smul_mulVec, hd, hc]
    simp
  refine ⟨c * he.cutGL (c⁻¹ * d), ?_, fun p k hki hkj ↦ ?_, fun p hpi hpj ↦ funext fun k ↦ ?_⟩
  · rw [hW]
    simp only [Function.update_self]
    linear_combination (-(e : A)) * hr + (r : A) * (q j - q i) * he' -
      (1 - (e : A)) * hs + (s : A) * (q i - q j) * he'
  · rw [hW, Function.update_of_ne hkj, Function.update_of_ne hkj, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hki hkj]
    ring
  · rw [hW]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hpi, hpj]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hkj, Function.comp_apply]
      rcases eq_or_ne k i with rfl | hki
      · rw [Equiv.swap_apply_left, hpj, hpi]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        ring

/-- For a finite set {lean}`t` of indices avoiding the pivot {lean}`i`, a single
$`W : \operatorname{GL} \iota R` sends {lean}`p` to a vector vanishing at every index of {lean}`t`,
and fixes every vector vanishing at {lean}`i` and on {lean}`t`. -/
theorem IsValuationPair.exists_mulVec_eq_zero_on (hR : R.IsValuationPair) (p : ι → A)
    {i : ι} {t : Finset ι} (hi : i ∉ t) :
    ∃ W : GL ι R, (∀ j ∈ t, (GeneralLinearGroup.map R.subtype W *ᵥ p) j = 0) ∧
      ∀ q : ι → A, q i = 0 → (∀ j ∈ t, q j = 0) → GeneralLinearGroup.map R.subtype W *ᵥ q = q := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert j t hj ih =>
    obtain ⟨hij, hi⟩ : i ≠ j ∧ i ∉ t := by simpa [eq_comm] using hi
    obtain ⟨W, hW, hWfix⟩ := ih hi
    obtain ⟨V, hVj, hV, hVfix⟩ :=
      hR.exists_mulVec_apply_eq_zero hij (GeneralLinearGroup.map R.subtype W *ᵥ p)
    refine ⟨V * W, fun k hk ↦ ?_, fun q hqi hqt ↦ ?_⟩ <;>
      simp only [map_mul, Units.val_mul, ← mulVec_mulVec]
    · obtain rfl | hk := Finset.mem_insert.1 hk
      · exact hVj
      · rw [hV _ k (fun h ↦ hi (h ▸ hk)) (fun h ↦ hj (h ▸ hk)), hW k hk]
    · rw [hWfix q hqi fun k hk ↦ hqt k (Finset.mem_insert_of_mem hk),
        hVfix q hqi (hqt j (Finset.mem_insert_self j t))]

/-- *Hermite form of one column over a valuation pair.* For a valuation pair $`R \subseteq A`, every
vector $`p : \iota \to A` and every index {lean}`i`, some $`W : \operatorname{GL} \iota R` sends
{lean}`p` to a multiple of the {lean}`i`-th basis vector: $`W p = (W p)_i \cdot e_i`. -/
theorem IsValuationPair.exists_mulVec_eq_single (hR : R.IsValuationPair) (p : ι → A) (i : ι) :
    ∃ W : GL ι R, GeneralLinearGroup.map R.subtype W *ᵥ p =
      Pi.single i ((GeneralLinearGroup.map R.subtype W *ᵥ p) i) := by
  obtain ⟨W, hW, -⟩ := hR.exists_mulVec_eq_zero_on p (i := i) (t := Finset.univ.erase i) (by simp)
  refine ⟨W, funext fun k ↦ ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · simp
  · rw [Pi.single_eq_of_ne hk, hW k (by simp [hk])]

/-- *Hermite form of one column over a valuation pair*, in the form $`p = (V^{-1} p)_i \cdot V e_i`:
for a valuation pair $`R \subseteq A`, every $`p : \iota \to A` and every {lean}`i`, some
$`V : \operatorname{GL} \iota R` has $`p = (V^{-1} p)_i \cdot \operatorname{col}(V, i)`, where
$`\operatorname{col}(V, i) = V e_i` is the {lean}`i`-th column of $`V` read in {lean}`A`. -/
theorem IsValuationPair.exists_eq_smul_col (hR : R.IsValuationPair) (p : ι → A) (i : ι) :
    ∃ V : GL ι R, p = ((GeneralLinearGroup.map R.subtype V⁻¹).val *ᵥ p) i •
      (GeneralLinearGroup.map R.subtype V).val.col i := by
  obtain ⟨W, hW⟩ := hR.exists_mulVec_eq_single p i
  refine ⟨W⁻¹, ?_⟩
  rw [inv_inv, map_inv]
  calc p = (GeneralLinearGroup.map R.subtype W)⁻¹.val *ᵥ
        (GeneralLinearGroup.map R.subtype W *ᵥ p) := by
        simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    _ = _ := by
        rw [hW, mulVec_single]
        ext k
        simp [mul_comm]

/-- *Triangular row reduction of a rectangular matrix over a valuation pair.* For a valuation pair
$`R \subseteq A`, a matrix {lean}`y : Matrix ι k A`, an embedding $`e : k \hookrightarrow \iota` and
a weight $`b : k \to \alpha` into a preorder, some $`W : \operatorname{GL} \iota R` makes the rows
of $`W \cdot y` indexed by {lean}`e` block triangular for {lean}`b`, and clears every row of
$`W \cdot y` outside the range of {lean}`e`. -/
theorem IsValuationPair.exists_blockTriangular_and_eq_zero_off_range (hR : R.IsValuationPair)
    {k α : Type*} [Preorder α] (y : Matrix ι k A) (e : k ↪ ι) (b : k → α) :
    ∃ W : GL ι R,
      (((GeneralLinearGroup.map R.subtype W).val * y).submatrix e id).BlockTriangular b ∧
      ∀ i ∉ Set.range e, ∀ j, ((GeneralLinearGroup.map R.subtype W).val * y) i j = 0 := by
  classical
  have : Fintype k := .ofInjective e e.injective
  -- Replace `b` by an injective weight `f : k → ℕ` that strictly increases along `b`.
  obtain ⟨f, hf, hfb⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt b
  -- Reduce the columns in order of increasing `f`: a reduced column `j` vanishes in every row `i`
  -- such that `f j < f c` whenever `i = e c`. To add the column `a`, clear these rows for `a`
  -- against the pivot row `e a`; the earlier columns vanish in all of them, so the clearing leaves
  -- them unchanged.
  have reduce (s : Finset k) : ∃ W : GL ι R, ∀ j ∈ s, ∀ i, (∀ c, e c = i → f j < f c) →
      ((GeneralLinearGroup.map R.subtype W).val * y) i j = 0 := by
    induction s using Finset.induction_on_max_value f with
    | empty => exact ⟨1, by simp⟩
    | insert a s ha hmax ih =>
      obtain ⟨W, hW⟩ := ih
      obtain ⟨V, hV, hVfix⟩ :=
        hR.exists_mulVec_eq_zero_on (((GeneralLinearGroup.map R.subtype W).val * y).col a)
          (i := e a) (t := {i | ∀ c, e c = i → f a < f c}) (by simp)
      have hcol (i j) : ((GeneralLinearGroup.map R.subtype (V * W)).val * y) i j =
          ((GeneralLinearGroup.map R.subtype V).val *ᵥ
            ((GeneralLinearGroup.map R.subtype W).val * y).col j) i := by
        rw [map_mul, Units.val_mul, Matrix.mul_assoc, ← col_mul_eq_mulVec_col, col_apply]
      refine ⟨V * W, fun j hj i hji ↦ ?_⟩
      rw [hcol]
      obtain rfl | hjs := Finset.mem_insert.1 hj
      · exact hV i (by simpa using hji)
      · have hja : f j < f a := (hmax j hjs).lt_of_ne fun h ↦ ha (hf h ▸ hjs)
        rw [hVfix (((GeneralLinearGroup.map R.subtype W).val * y).col j)
          (hW j hjs (e a) fun c hc ↦ e.injective hc ▸ hja)
          fun i hi ↦ hW j hjs i fun c hc ↦ hja.trans ((Finset.mem_filter.1 hi).2 c hc)]
        exact hW j hjs i hji
  obtain ⟨W, hW⟩ := reduce Finset.univ
  refine ⟨W, fun i j hji ↦ hW j (Finset.mem_univ j) (e i) fun c hc ↦ ?_,
    fun i hi j ↦ hW j (Finset.mem_univ j) i fun c hc ↦ (hi ⟨c, hc⟩).elim⟩
  exact e.injective hc ▸ hfb _ _ hji

/-- *Triangular row reduction over a valuation pair.* For a valuation pair $`R \subseteq A`, every
square matrix {lean}`M` over {lean}`A` and every $`b : \iota \to \alpha` into a preorder, some
$`W : \operatorname{GL} \iota R` makes $`W \cdot M` block triangular for {lean}`b`:
$`(W \cdot M)(i, j) = 0` whenever $`b(j) < b(i)`. -/
theorem IsValuationPair.exists_blockTriangular_mul (hR : R.IsValuationPair) {α : Type*}
    [Preorder α] (b : ι → α) (M : Matrix ι ι A) :
    ∃ W : GL ι R, ((GeneralLinearGroup.map R.subtype W).val * M).BlockTriangular b := by
  obtain ⟨W, hW, -⟩ :=
    hR.exists_blockTriangular_and_eq_zero_off_range M (Function.Embedding.refl ι) b
  exact ⟨W, hW⟩

/-- *Iwasawa decomposition over a valuation pair.* For a valuation pair $`R \subseteq A`, every
square matrix {lean}`M` over {lean}`A` and every $`b : \iota \to \alpha` into a preorder, some
$`k : \operatorname{GL} \iota R` makes $`M \cdot k` block triangular for {lean}`b`. Thus
$`M = (M \cdot k) \cdot k^{-1}` is a block triangular matrix times a matrix of {lean}`GL ι R`, and
the block triangular factor is invertible when {lean}`M` is. -/
theorem IsValuationPair.exists_mul_blockTriangular (hR : R.IsValuationPair) {α : Type*}
    [Preorder α] (b : ι → α) (M : Matrix ι ι A) :
    ∃ k : GL ι R, (M * (GeneralLinearGroup.map R.subtype k).val).BlockTriangular b := by
  obtain ⟨W, hW⟩ := hR.exists_blockTriangular_mul (OrderDual.toDual ∘ b) Mᵀ
  refine ⟨(GeneralLinearGroup.transposeMulEquiv ι W).unop, ?_⟩
  have hk : (GeneralLinearGroup.map R.subtype (GeneralLinearGroup.transposeMulEquiv ι W).unop).val =
      (GeneralLinearGroup.map R.subtype W).valᵀ := by
    ext r c
    simp [GeneralLinearGroup.map_apply]
  rw [hk]
  rw [← transpose_transpose M, ← transpose_mul]
  exact hW.transpose

omit [DecidableEq ι] in
/-- *Primitive bases over a valuation pair.* For a valuation pair $`R \subseteq A`, a matrix
{lean}`P` with a left inverse over {lean}`A` becomes primitive after a change of basis: for some
$`U : \operatorname{GL} \kappa A`, the matrix $`P \cdot U` has entries in {lean}`R` and a left
inverse with entries in {lean}`R`. -/
theorem IsValuationPair.exists_mul_apply_mem_and_mul_mul_eq_one (hR : R.IsValuationPair)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Matrix ι κ A} {L : Matrix κ ι A} (hL : L * P = 1) :
    ∃ (U : GL κ A) (N : Matrix κ ι A), (∀ i j, (P * U.val) i j ∈ R) ∧ (∀ j i, N j i ∈ R) ∧
      N * (P * U.val) = 1 := by
  classical
  -- Some `W : GL R` reduces `[P; 0]` to `[0; S]`; then `U = S⁻¹` works.
  obtain ⟨W, -, hW⟩ := hR.exists_blockTriangular_and_eq_zero_off_range (fromRows P 0)
    (Function.Embedding.inr (α := ι) (β := κ)) fun _ ↦ (0 : ℕ)
  set w := (GeneralLinearGroup.map R.subtype W).val
  set w' := (GeneralLinearGroup.map R.subtype W⁻¹).val
  have hww : w' * w = 1 := by
    have h : GeneralLinearGroup.map R.subtype W⁻¹ * GeneralLinearGroup.map R.subtype W = 1 := by
      simp
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val h
  let N : Matrix κ ι A := of fun c i ↦ w (.inr c) (.inl i)
  let V : Matrix ι κ A := of fun i c ↦ w' (.inl i) (.inr c)
  have hwQ : w * fromRows P 0 = fromRows 0 (N * P) := by
    ext (a | c) j
    · simpa using hW (.inl a) (by simp) j
    · simp [N, Matrix.mul_apply, Fintype.sum_sum_type]
  -- Then `P = V * S` for `S = N * P`, so `S` is invertible with inverse `L * V`.
  have hPVS : P = V * (N * P) := by
    have h := congrArg (w' * ·) hwQ
    simp only [← Matrix.mul_assoc, hww, Matrix.one_mul] at h
    ext i j
    simpa [V, Matrix.mul_apply, Fintype.sum_sum_type] using congrArg (fun M ↦ M (.inl i) j) h
  have hSU : L * V * (N * P) = 1 := by rw [Matrix.mul_assoc, ← hPVS, hL]
  have hPU : P * (L * V) = V := by
    rw [hPVS, Matrix.mul_assoc, mul_eq_one_comm.1 hSU, Matrix.mul_one]
  refine ⟨⟨L * V, N * P, hSU, mul_eq_one_comm.1 hSU⟩, N, fun i j ↦ ?_, fun j i ↦ by simp [N, w],
    ?_⟩ <;> simp only [hPU]
  · simp [V, w']
  · rw [← hPU, ← Matrix.mul_assoc]
    exact mul_eq_one_comm.1 hSU

end Subring
