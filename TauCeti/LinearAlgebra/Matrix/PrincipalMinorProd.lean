/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of principal minors of a given weight

Let $`K` be a field, $`\iota` a finite index type and $`w : \iota \to \mathbb{Z}` a weight. For
$`t : \mathbb{Z}` let $`S_t = \{a \mid t \le w(a)\}`, a superlevel set of $`w`. The *product of
principal minors of weight $`w`* of a square matrix $`g` is

$`m_w(g) = \prod_{t \in \mathbb{Z}} \det(g_{S_t}) \cdot \det(g)^{-[t \le 0]}`,

where $`g_S` is the principal submatrix of $`g` on $`S` (with $`\det g_\emptyset = 1`) and
$`[t \le 0]` is $`1` if $`t \le 0` and $`0` otherwise. For invertible $`g` almost all factors are
$`1`: for $`t > \max |w|` the set $`S_t` is empty, and for $`t \le -\max |w|` it is everything. The
definition {forward}`Matrix.principalMinorProd` applied to $`g` and $`w` takes the product over the
window $`-N < t \le N` with $`N = \max_a |w a|`; any larger window gives the same value when
$`\det g \ne 0` ({forward}`Matrix.principalMinorProd_eq_prod_Ioc`). For singular $`g` the value is
the product over this window, which has no further meaning.

On $`\operatorname{GL}_n(\mathbb{C})`, products of principal minors of this kind span the highest
weight lines of the polynomial representations twisted by powers of the determinant (not proved
here), and for a unitary group $`U(p, q)` the integrand of Flensted-Jensen's integral formula for
the coefficients of discrete series is built from functions $`m_w`. Their basic property, proved
here, is equivariance under triangular matrices. If $`b` is block upper triangular for the order on
the indices given by the decreasing values of $`w`, then $`b` maps the coordinates of every $`S_t`
into themselves, so $`m_w(x b) = m_w(x) \cdot m_w(b)`
({forward}`Matrix.BlockTriangular.principalMinorProd_mul_right`), and dually
$`m_w(b x) = m_w(b) \cdot m_w(x)` when $`b` is block upper triangular for increasing $`w`
({forward}`Matrix.BlockTriangular.principalMinorProd_mul_left`). If $`b` is triangular for an
injective ranking of the indices, then $`m_w(b) = \prod_a b_{aa}^{w_a}`
({forward}`Matrix.BlockTriangular.principalMinorProd_eq_diagChar`).

## Main definitions

* {forward}`Matrix.principalMinorProd` applied to $`g` and $`w`: the product of principal minors of
  weight $`w`.
* {forward}`Matrix.diagChar` applied to $`w` and $`b`: the diagonal character of a weight,
  $`\prod_a b_{aa}^{w(a)}`; by {forward}`Matrix.BlockTriangular.principalMinorProd_eq_diagChar` it
  is the value of $`m_w` on a matrix triangular for an injective ranking with nonzero diagonal
  entries.

## Main results

* {forward}`Matrix.principalMinorProd_eq_prod_Ioc_of_le`,
  {forward}`Matrix.principalMinorProd_eq_prod_Ioc`: for $`\det g \ne 0`, the product may be taken
  over any interval {forward_lean (ns := Matrix)}`Finset.Ioc (a : ℤ) b` containing $`0` and all
  $`w(i)` (in particular $`-N < t \le N` with $`N \ge \max |w|`).
* {forward}`Matrix.principalMinorProd_mul_of_principalMinor_mul`: $`m_w` is multiplicative on a pair
  of matrices whose principal minors on the superlevel sets of $`w` are.
* {forward}`Matrix.BlockTriangular.principalMinorProd_mul_right`,
  {forward}`Matrix.BlockTriangular.principalMinorProd_mul_left`: equivariance under block triangular
  matrices.
* {forward}`Matrix.principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod`,
  {forward}`Matrix.principalMinorProd_diagonal`,
  {forward}`Matrix.BlockTriangular.principalMinorProd_eq_diagChar`: the value $`\prod_a d_a^{w_a}`
  on matrices whose principal minors are the products of the nonzero numbers $`d_a`, such as
  diagonal and triangular matrices.
* {forward}`Matrix.principalMinorProd_zero`, {forward}`Matrix.principalMinorProd_one`,
  {forward}`Matrix.principalMinorProd_const`, {forward}`Matrix.principalMinorProd_const_add`,
  {forward}`Matrix.principalMinorProd_natCast_eq_prod_range`,
  {forward}`Matrix.principalMinorProd_smul`, {forward}`Matrix.principalMinorProd_transpose`,
  {forward}`Matrix.principalMinorProd_map`: the weight zero, the identity matrix, constant weights
  ($`m_k(g) = \det(g)^k`), constant shifts ($`m_{k + w}(g) = \det(g)^k \cdot m_w(g)`), nonnegative
  integer weights, scalar multiples, transposition and field homomorphisms.
* {forward}`Matrix.principalMinorProd_eq_one_of_eq_one_of_ne_zero`,
  {forward}`Matrix.principalMinorProd_mul_of_eq_one_of_ne_zero`: an invertible matrix equal to the
  identity on all nonzero-weight rows has $`m_w(x) = 1`, and if it is also block triangular for
  $`w`, left multiplication by $`x` preserves $`m_w`.
* {forward}`Matrix.diagChar_add`, {forward}`Matrix.BlockTriangular.diagChar_mul`,
  {forward}`Matrix.BlockTriangular.diagChar_inv`: additivity of
  {forward (full := Matrix.diagChar)}`diagChar` in the weight and multiplicativity / inversion on
  block-triangular matrices for an injective ranking.

## References

* M. Flensted-Jensen, _Discrete series for semisimple symmetric spaces_, Ann. of Math. 111 (1980),
  253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the definition here follows the source's definition
  New.weightMinors, {forward}`Matrix.diagChar` follows the source's definition New.diagChar in
  [src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean][Defs], and
  {forward}`Matrix.principalMinorProd_eq_one_of_eq_one_of_ne_zero` /
  {forward}`Matrix.principalMinorProd_mul_of_eq_one_of_ne_zero` are adapted from the source's lemma
  [New.DiscreteSeries.principalMinor\_eq\_ite\_det][Localization-356] and the source's lemma
  [New.DiscreteSeries.weightMinors\_mul\_eq\_of\_zero\_weight\_block][Localization-371] in
  [src/New/Appendix/DiscreteSeries/Localization.lean][Localization].

[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean
[Localization]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Localization.lean
[Localization-356]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Localization.lean#L356
[Localization-371]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Localization.lean#L371
-/

public section

open Finset OrderDual

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The *product of principal minors of weight {lean}`w`* of a square matrix {lean}`g`:
$`m_w(g) = \prod_t \det(g_{S_t}) \cdot \det(g)^{-[t \le 0]}` with $`S_t = \{a \mid t \le w(a)\}`,
the product taken over the window $`-N < t \le N` with $`N = \max_a |w a|`, outside of which every
factor is $`1` when {lean}`g` is invertible ({forward}`Matrix.principalMinorProd_eq_prod_Ioc`). -/
def principalMinorProd (g : Matrix ι ι K) (w : ι → ℤ) : K :=
  ∏ t ∈ Ioc (-((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ))
      ((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ),
    g.principalMinor {a | t ≤ w a} / if t ≤ 0 then g.det else 1

/-- The defining formula of {name}`Matrix.principalMinorProd`, valid for every {lean}`g`. -/
theorem principalMinorProd_def (g : Matrix ι ι K) (w : ι → ℤ) :
    g.principalMinorProd w =
      ∏ t ∈ Ioc (-((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ))
          ((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ),
        g.principalMinor {a | t ≤ w a} / if t ≤ 0 then g.det else 1 :=
  (rfl)

omit [DecidableEq ι] in
/-- Every entry of a weight is bounded in absolute value by the window of
{name}`Matrix.principalMinorProd`. -/
private theorem natAbs_le_sup_natAbs (w : ι → ℤ) (a : ι) :
    (w a).natAbs ≤ univ.sup fun a ↦ (w a).natAbs :=
  le_sup (f := fun a ↦ (w a).natAbs) (mem_univ a)

/-- For invertible {lean}`g`, the product of principal minors of weight {lean}`w` may be taken over
any interval {lean}`Ioc a b` containing $`0` and every value $`w(i)` ($`a \le 0 \le b` and
$`a \le w i \le b`). -/
theorem principalMinorProd_eq_prod_Ioc_of_le {g : Matrix ι ι K} (hg : g.det ≠ 0) {w : ι → ℤ}
    {a b : ℤ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (ha : ∀ i, a ≤ w i) (hb : ∀ i, w i ≤ b) :
    g.principalMinorProd w =
      ∏ t ∈ Ioc a b, g.principalMinor {i | t ≤ w i} / if t ≤ 0 then g.det else 1 := by
  let N : ℕ := max (univ.sup fun i ↦ (w i).natAbs) (max a.natAbs b.natAbs)
  have hsub (c d : ℤ) (hc : -(N : ℤ) ≤ c) (hd : d ≤ N)
      (hc0 : c ≤ 0) (hd0 : 0 ≤ d) (hcw : ∀ i, c ≤ w i) (hdw : ∀ i, w i ≤ d) :
      ∏ t ∈ Ioc c d, g.principalMinor {i | t ≤ w i} / (if t ≤ 0 then g.det else 1) =
        ∏ t ∈ Ioc (-(N : ℤ)) N, g.principalMinor {i | t ≤ w i} / (if t ≤ 0 then g.det else 1) := by
    refine prod_subset (fun t ht ↦ by simp only [mem_Ioc] at ht ⊢; omega) fun t ht hnt ↦ ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht hnt
    rcases hnt with hnt | hnt
    · have hS : ({i | t ≤ w i} : Finset ι) = univ := eq_univ_of_forall fun i ↦ by
        have := hcw i; simp only [mem_filter, mem_univ, true_and]; omega
      rw [hS, principalMinor_univ, ite_eq_left (by omega), div_self hg]
    · have hS : ({i | t ≤ w i} : Finset ι) = ∅ := filter_false_of_mem fun i _ ↦ by
        have := hdw i; omega
      rw [hS, principalMinor_empty, ite_eq_right (by omega), div_one]
  rw [principalMinorProd_def, hsub _ _ (by omega) (by omega) (by omega) (by omega)
    (fun i ↦ by have := natAbs_le_sup_natAbs w i; omega)
    (fun i ↦ by have := natAbs_le_sup_natAbs w i; omega),
    ← hsub a b (by omega) (by omega) ha0 hb0 ha hb]

/-- For invertible {lean}`g`, the product of principal minors of weight {lean}`w` may be taken over
any window $`-N < t \le N` with $`|w a| \le N` for every $`a`. -/
theorem principalMinorProd_eq_prod_Ioc {g : Matrix ι ι K} (hg : g.det ≠ 0) {w : ι → ℤ} {N : ℕ}
    (hN : ∀ a, (w a).natAbs ≤ N) :
    g.principalMinorProd w =
      ∏ t ∈ Ioc (-(N : ℤ)) N, g.principalMinor {a | t ≤ w a} / if t ≤ 0 then g.det else 1 :=
  principalMinorProd_eq_prod_Ioc_of_le hg (by omega) (by omega)
    (fun a ↦ by have := hN a; omega) (fun a ↦ by have := hN a; omega)

/-- The product of principal minors of weight $`0` is $`1`. -/
@[simp]
theorem principalMinorProd_zero (g : Matrix ι ι K) : g.principalMinorProd 0 = 1 := by
  simp [principalMinorProd_def]

/-- The product of principal minors of the identity matrix is $`1`. -/
@[simp]
theorem principalMinorProd_one (w : ι → ℤ) : (1 : Matrix ι ι K).principalMinorProd w = 1 := by
  simp [principalMinorProd_def]

/-- The product of principal minors is unchanged by transposition. -/
@[simp]
theorem principalMinorProd_transpose (g : Matrix ι ι K) (w : ι → ℤ) :
    gᵀ.principalMinorProd w = g.principalMinorProd w := by
  simp [principalMinorProd_def]

/-- A field homomorphism carries the product of principal minors to the product of principal
minors of the mapped matrix. -/
@[simp]
theorem principalMinorProd_map {L : Type*} [Field L] (f : K →+* L) (g : Matrix ι ι K)
    (w : ι → ℤ) : (g.map f).principalMinorProd w = f (g.principalMinorProd w) := by
  simp [principalMinorProd_def, map_prod, map_div₀, apply_ite, RingHom.map_det]

/-- The product of principal minors of weight {lean}`w` is multiplicative on a pair of matrices
whose principal minors on the superlevel sets $`\{a \mid t \le w(a)\}` are multiplicative. -/
theorem principalMinorProd_mul_of_principalMinor_mul (x y : Matrix ι ι K) {w : ι → ℤ}
    (h : ∀ t : ℤ, (x * y).principalMinor {a | t ≤ w a} =
      x.principalMinor {a | t ≤ w a} * y.principalMinor {a | t ≤ w a}) :
    (x * y).principalMinorProd w = x.principalMinorProd w * y.principalMinorProd w := by
  rw [principalMinorProd_def, principalMinorProd_def, principalMinorProd_def, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [h, det_mul]
  split_ifs
  · exact mul_div_mul_comm _ _ _ _
  · simp only [div_one]

/-- If {lean}`b` is block upper triangular for the decreasing values of {lean}`w` (no entry of
{lean}`b` leads from an index to one of smaller weight), then
$`m_w(x \cdot b) = m_w(x) \cdot m_w(b)`. -/
theorem BlockTriangular.principalMinorProd_mul_right {b : Matrix ι ι K} {w : ι → ℤ}
    (hb : b.BlockTriangular (toDual ∘ w)) (x : Matrix ι ι K) :
    (x * b).principalMinorProd w = x.principalMinorProd w * b.principalMinorProd w := by
  refine principalMinorProd_mul_of_principalMinor_mul x b fun t ↦
    principalMinor_mul_of_apply_eq_zero_right x b fun i hi j hj ↦ hb ?_
  simp only [mem_filter, mem_univ, true_and, not_le] at hi hj
  exact toDual_lt_toDual.mpr (hi.trans_le hj)

/-- If {lean}`b` is block upper triangular for the increasing values of {lean}`w` (no entry of
{lean}`b` leads from an index to one of larger weight), then
$`m_w(b \cdot x) = m_w(b) \cdot m_w(x)`. -/
theorem BlockTriangular.principalMinorProd_mul_left {b : Matrix ι ι K} {w : ι → ℤ}
    (hb : b.BlockTriangular w) (x : Matrix ι ι K) :
    (b * x).principalMinorProd w = b.principalMinorProd w * x.principalMinorProd w := by
  refine principalMinorProd_mul_of_principalMinor_mul b x fun t ↦
    principalMinor_mul_of_apply_eq_zero_left b x fun i hi j hj ↦ hb ?_
  simp only [mem_filter, mem_univ, true_and, not_le] at hi hj
  exact hj.trans_le hi

/-- If every principal minor of {lean}`g` is the product of the corresponding entries of a family
{lean}`d` of nonzero numbers, then $`m_w(g) = \prod_a d_a^{w_a}`. -/
theorem principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod {g : Matrix ι ι K} {d : ι → K}
    (hd : ∀ a, d a ≠ 0) (h : ∀ s, g.principalMinor s = ∏ a ∈ s, d a) (w : ι → ℤ) :
    g.principalMinorProd w = ∏ a, d a ^ w a := by
  have hdet : g.det = ∏ a, d a := by rw [← principalMinor_univ, h]
  rw [principalMinorProd_def]
  -- Write each factor as a product over the indices, and exchange the two products.
  have hfactor : ∀ t : ℤ, g.principalMinor {a | t ≤ w a} / (if t ≤ 0 then g.det else 1) =
      ∏ a, (if t ≤ w a then d a else 1) / (if t ≤ 0 then d a else 1) := by
    intro t
    rw [h, prod_filter, prod_div_distrib, hdet]
    split_ifs <;> simp
  simp_rw [hfactor]
  rw [prod_comm]
  exact prod_congr rfl fun a _ ↦ prod_Ioc_ite_div_ite_eq_zpow (hd a) (natAbs_le_sup_natAbs w a)

/-- The product of principal minors of weight {lean}`w` of a diagonal matrix with nonzero entries
{lean}`d` is $`\prod_a d_a^{w_a}`. -/
theorem principalMinorProd_diagonal {d : ι → K} (hd : ∀ a, d a ≠ 0) (w : ι → ℤ) :
    (diagonal d).principalMinorProd w = ∏ a, d a ^ w a :=
  principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod hd (principalMinor_diagonal d) w

section DiagChar

variable {L : Type*} [DivisionCommMonoid L]

omit [DecidableEq ι] in
/-- The *diagonal character* of a weight $`w : \iota \to \mathbb{Z}` at a square matrix {lean}`b`:
the product over $`i` of the diagonal entries $`b_{ii}` raised to the powers $`w(i)`. For a general
matrix {lean}`b` this is only the product of the diagonal powers — in particular it is not
multiplicative in {lean}`b`. It becomes a transformation factor under the hypotheses of
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant")}`TauCeti.IsKDominant.principalMinorProd_mul_right`:
for a $`K`-dominant weight {lean}`w`, an injective ordering $`o`, and a matrix {lean}`b` block
diagonal for $`\varepsilon` and triangular for $`o` with nonzero diagonal entries,
$`m_w(x \cdot b) = m_w(x) \cdot \operatorname{diagChar}(w, b)`.
-/
noncomputable def diagChar (w : ι → ℤ) (b : Matrix ι ι L) : L := ∏ i : ι, b i i ^ w i

omit [DecidableEq ι] in
/-- Definitional unfolding of {name}`Matrix.diagChar`. -/
theorem diagChar_def (w : ι → ℤ) (b : Matrix ι ι L) :
    diagChar w b = ∏ i : ι, b i i ^ w i := (rfl)

omit [DecidableEq ι] in
/-- The diagonal character of the zero weight is $`1`. -/
@[simp]
theorem diagChar_zero (b : Matrix ι ι L) : diagChar (0 : ι → ℤ) b = 1 := by
  simp [diagChar]

end DiagChar

section DiagCharOne

variable {L : Type*} [DivisionCommMonoid L] [Zero L]

/-- The diagonal character of the identity matrix is $`1`. (The {lean}`Zero L` hypothesis is
what the identity matrix itself is built from: its off-diagonal entries are $`0`.) -/
@[simp]
theorem diagChar_one (w : ι → ℤ) : diagChar w (1 : Matrix ι ι L) = 1 := by
  simp [diagChar]

end DiagCharOne

/-- The product of principal minors of weight {lean}`w` of a matrix that is triangular for an
injective ranking of the indices, with nonzero diagonal entries, is the diagonal character
{lean}`Matrix.diagChar w b`. -/
theorem BlockTriangular.principalMinorProd_eq_diagChar {α : Type*} [LinearOrder α]
    {b : Matrix ι ι K} {o : ι → α} (hb : b.BlockTriangular o) (ho : Function.Injective o)
    (hd : ∀ a, b a a ≠ 0) (w : ι → ℤ) : b.principalMinorProd w = diagChar w b :=
  principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod hd (hb.principalMinor_eq_prod_diag ho) w

/-- For singular {lean}`g` and a nonzero weight, the window of {name}`Matrix.principalMinorProd`
contains $`t = 0`, whose factor has the denominator {lean}`det g = 0`; so the product is the junk
value $`0`. -/
private theorem principalMinorProd_eq_zero_of_det_eq_zero {g : Matrix ι ι K} (hg : g.det = 0)
    {w : ι → ℤ} {a : ι} (ha : w a ≠ 0) : g.principalMinorProd w = 0 := by
  have := natAbs_le_sup_natAbs w a
  refine prod_eq_zero (i := 0) (mem_Ioc.mpr ⟨by omega, by omega⟩) ?_
  rw [ite_eq_left (le_refl (0 : ℤ)), hg, div_zero]

/-- For a constant weight {lean}`k`, the product of principal minors is $`\det(g)^k`. -/
@[simp]
theorem principalMinorProd_const (g : Matrix ι ι K) (k : ℤ) :
    g.principalMinorProd (fun _ ↦ k) = g.det ^ k := by
  by_cases hg : g.det = 0
  · -- A singular matrix has a nonempty index type, and both sides are the junk value `0`.
    rcases eq_or_ne k 0 with rfl | hk
    · exact (principalMinorProd_zero g).trans (zpow_zero _).symm
    obtain ⟨a⟩ : Nonempty ι := not_isEmpty_iff.mp fun _ ↦ one_ne_zero (det_isEmpty.symm.trans hg)
    rw [principalMinorProd_eq_zero_of_det_eq_zero hg (a := a) hk, hg, _root_.zero_zpow k hk]
  rw [principalMinorProd_eq_prod_Ioc hg (N := k.natAbs) fun _ ↦ le_rfl,
    ← prod_Ioc_ite_div_ite_eq_zpow hg le_rfl]
  refine prod_congr rfl fun t _ ↦ ?_
  -- The superlevel set of a constant weight is everything or nothing.
  by_cases htk : t ≤ k
  · rw [filter_true_of_mem fun _ _ ↦ htk, principalMinor_univ, ite_eq_left htk]
  · rw [filter_false_of_mem fun _ _ ↦ htk, principalMinor_empty, ite_eq_right htk]

/-- Shifting every entry of a weight by a constant $`k : \mathbb{Z}` multiplies
{name}`principalMinorProd` of an invertible matrix by $`\det(g)^k`. -/
theorem principalMinorProd_const_add {g : Matrix ι ι K} (hg : g.det ≠ 0) (w : ι → ℤ) (k : ℤ) :
    g.principalMinorProd (fun a ↦ k + w a) = g.det ^ k * g.principalMinorProd w := by
  set M := (univ.sup fun a ↦ (w a).natAbs) + k.natAbs
  rw [principalMinorProd_eq_prod_Ioc hg (N := M)
      (fun a ↦ by have := natAbs_le_sup_natAbs w a; omega),
    ← prod_Ioc_ite_div_ite_eq_zpow hg (N := M) (by omega : k.natAbs ≤ M),
    principalMinorProd_eq_prod_Ioc_of_le hg (a := -(M : ℤ) - k) (b := M - k)
      (by omega) (by omega)
      (fun a ↦ by have := natAbs_le_sup_natAbs w a; omega)
      (fun a ↦ by have := natAbs_le_sup_natAbs w a; omega)]
  have hshift :
      ∏ s ∈ Ioc (-(M : ℤ) - k) (M - k),
          g.principalMinor {a | s ≤ w a} / (if s ≤ 0 then g.det else 1) =
        ∏ t ∈ Ioc (-(M : ℤ)) M,
          g.principalMinor {a | t - k ≤ w a} / (if t - k ≤ 0 then g.det else 1) :=
    (Finset.prod_bij (fun t _ ↦ t - k)
      (fun t ht ↦ by simp only [mem_Ioc] at ht ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun s hs ↦ ⟨s + k, by simp only [mem_Ioc] at hs ⊢; omega, by omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hshift, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun t _ ↦ ?_
  have hset : ({a | t ≤ k + w a} : Finset ι) = ({a | t - k ≤ w a} : Finset ι) := by
    ext a; simp only [mem_filter, mem_univ, true_and]; omega
  rw [hset]
  have hle : (t ≤ k) ↔ (t - k ≤ 0) := by omega
  simp only [hle]
  split_ifs <;> field_simp [hg]

/-- For an invertible matrix {lean}`g` and a nonnegative weight $`w : \iota \to \mathbb{N}` bounded
by {lean}`M`, {lean}`g.principalMinorProd (fun a ↦ (w a : ℤ))` is the product over $`0 \le j < M` of
the principal minors on $`\{a \mid j < w(a)\}`. -/
theorem principalMinorProd_natCast_eq_prod_range {g : Matrix ι ι K} (hg : g.det ≠ 0)
    {w : ι → ℕ} {M : ℕ} (hM : ∀ a, w a ≤ M) :
    g.principalMinorProd (fun a ↦ (w a : ℤ)) =
      ∏ j ∈ Finset.range M, g.principalMinor {a | j < w a} := by
  rw [principalMinorProd_eq_prod_Ioc_of_le hg (a := 0) (b := M) le_rfl (Nat.cast_nonneg M)
    (fun a ↦ Nat.cast_nonneg (w a)) (fun a ↦ Nat.cast_le.mpr (hM a))]
  refine Finset.prod_bij (fun t _ ↦ (t - 1).toNat)
    (fun t ht ↦ by simp only [mem_Ioc, mem_range] at ht ⊢; omega)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [mem_Ioc] at ht₁ ht₂; omega)
    (fun j hj ↦ ⟨(j : ℤ) + 1, by simp only [mem_Ioc, mem_range] at hj ⊢; omega, by omega⟩)
    fun t ht ↦ ?_
  rw [mem_Ioc] at ht
  rw [ite_eq_right (by omega), div_one]
  congr 1; ext a; simp only [mem_filter, mem_univ, true_and]; omega

/-- Scaling a matrix by a nonzero {lean}`c` scales its product of principal minors of weight
{lean}`w` by $`c^{\sum_a w_a}`. -/
theorem principalMinorProd_smul {c : K} (hc : c ≠ 0) (g : Matrix ι ι K) (w : ι → ℤ) :
    (c • g).principalMinorProd w = c ^ (∑ a, w a) * g.principalMinorProd w := by
  rw [smul_eq_diagonal_mul, (blockTriangular_diagonal _).principalMinorProd_mul_left,
    principalMinorProd_diagonal fun _ ↦ hc, prod_zpow_eq_zpow_sum_of_isUnit _ hc.isUnit]

/-- An invertible matrix that agrees with the identity on every row $`i` with $`w i \ne 0` has
$`m_w(x) = 1`: its superlevel principal minor on $`\{a \mid t \le w(a)\}` is {lean}`det x` for
$`t \le 0` and $`1` for $`t > 0`. -/
theorem principalMinorProd_eq_one_of_eq_one_of_ne_zero {x : Matrix ι ι K} (hx_det : x.det ≠ 0)
    {w : ι → ℤ} (hx : ∀ i j : ι, w i ≠ 0 → x i j = (1 : Matrix ι ι K) i j) :
    x.principalMinorProd w = 1 := by
  rw [principalMinorProd_def]
  refine prod_eq_one fun t _ ↦ ?_
  set s : Finset ι := univ.filter fun a ↦ t ≤ w a
  have hs : ∀ i, w i = 0 → (i ∈ s ↔ t ≤ 0) := fun i hi ↦ by simp [s, hi]
  clear_value s
  by_cases ht : t ≤ 0
  · have hcol : ∀ k ∉ Set.range (Function.Embedding.subtype (· ∈ s)), ∀ i,
        xᵀ i k = (1 : Matrix ι ι K) i k := fun k hk i ↦ by
      rw [← transpose_one, transpose_apply, transpose_apply]
      exact hx k i fun h0 ↦ hk ⟨⟨k, (hs k h0).2 ht⟩, rfl⟩
    rw [ite_eq_left ht, div_eq_one_iff_eq hx_det, ← det_transpose,
      det_eq_det_submatrix_of_col_eq_one xᵀ _ hcol, principalMinor_def, ← transpose_submatrix,
      det_transpose, Function.Embedding.coe_subtype]
  · rw [ite_eq_right ht, div_one]
    have h1 : x.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [hx i j fun h0 ↦ ht ((hs i h0).1 hi), Matrix.one_apply, Subtype.ext_iff]
    rw [principalMinor_def, h1, det_one]

/-- Left multiplication by an invertible matrix {lean}`x` that is block triangular for {lean}`w` and
agrees with the identity on all nonzero-weight rows preserves $`m_w`. -/
theorem principalMinorProd_mul_of_eq_one_of_ne_zero {x : Matrix ι ι K} (hx_det : x.det ≠ 0)
    {w : ι → ℤ} (hx_tri : x.BlockTriangular w)
    (hx : ∀ i j : ι, w i ≠ 0 → x i j = (1 : Matrix ι ι K) i j) (y : Matrix ι ι K) :
    (x * y).principalMinorProd w = y.principalMinorProd w := by
  rw [hx_tri.principalMinorProd_mul_left, principalMinorProd_eq_one_of_eq_one_of_ne_zero hx_det hx,
    one_mul]

section DiagCharAdd

variable {L : Type*} [CommGroupWithZero L]

omit [DecidableEq ι] in
/-- The diagonal character is additive in the weight, at a matrix with nonzero diagonal
entries: the $`\mathbb{Z}`-powers of each diagonal entry multiply. (The nonvanishing is needed:
for a zero diagonal entry and weights $`1, -1` the two sides are $`0^0 = 1` and
$`0^1 \cdot 0^{-1} = 0`.) -/
theorem diagChar_add {w w' : ι → ℤ} {b : Matrix ι ι L} (hd : ∀ i, b i i ≠ 0) :
    diagChar (w + w') b = diagChar w b * diagChar w' b := by
  simp only [diagChar_def, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (hd i) _ _

end DiagCharAdd

section DiagCharMul

variable {L : Type*} [Semifield L]

omit [DecidableEq ι] in
/-- The diagonal character is multiplicative on triangular products: for $`b, c` block
triangular for an injective ranking {lean}`o`, the diagonal entries of $`b \cdot c` are the products
of the diagonal entries, so the transformation factors multiply. -/
theorem BlockTriangular.diagChar_mul {α : Type*} [LinearOrder α] {b c : Matrix ι ι L}
    {o : ι → α} (hb : b.BlockTriangular o) (hc : c.BlockTriangular o)
    (ho : Function.Injective o) (w : ι → ℤ) :
    diagChar w (b * c) = diagChar w b * diagChar w c := by
  simp only [diagChar_def, ← Finset.prod_mul_distrib, ← mul_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiag := congrFun (hb.diag_mul ho hc) i
  simp only [Pi.mul_apply, diag_apply] at hdiag
  rw [hdiag]

end DiagCharMul

/-- The diagonal character sends the inverse of an invertible block-triangular matrix (for an
injective ranking) to the inverse of its diagonal character. -/
theorem BlockTriangular.diagChar_inv {α : Type*} [LinearOrder α] {b : Matrix ι ι K}
    {o : ι → α} (hb : b.BlockTriangular o) (ho : Function.Injective o) (hb_det : b.det ≠ 0)
    (w : ι → ℤ) :
    diagChar w b⁻¹ = (diagChar w b)⁻¹ := by
  have hunit : IsUnit b.det := isUnit_iff_ne_zero.2 hb_det
  let _ : Invertible b := invertibleOfIsUnitDet b hunit
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hb.diagChar_mul (blockTriangular_inv_of_blockTriangular hb) ho,
    mul_nonsing_inv b hunit, diagChar_one]

end Matrix
