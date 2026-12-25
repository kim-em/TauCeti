/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of leading principal minors as highest weight vectors

Let $`R` be a commutative ring and $`\iota` a finite linearly ordered index type. The group
$`\operatorname{GL}_{\iota}(R) \times \operatorname{GL}_{\iota}(R)` acts on the polynomial functions
$`\operatorname{MvPolynomial}(\iota \times \iota, R)` in the entries of a matrix by
$`((g_1, g_2) \cdot f)(X) = f(g_1^{-1} \cdot X \cdot g_2)` ({name}`TauCeti.mvPolynomialMatrixRep`).

Over a field of characteristic zero, the homogeneous components of this representation carry the
Cauchy decomposition $`\bigoplus_\lambda F_\lambda^\vee \otimes F_\lambda` into tensor products of
irreducible representations, and with respect to the lower triangular Borel subgroup in the first
factor and the upper triangular Borel subgroup in the second, the highest weight line of the summand
indexed by $`\lambda = (c_1 \ge c_2 \ge \cdots)` is spanned by the product of leading principal
minors

$`\Delta_\lambda = \prod_i \Delta_i^{c_i - c_{i+1}}`,

where $`\Delta_i` is the determinant of the upper left $`i \times i` block of the generic matrix.
Over a general commutative ring there is only a filtration. This file proves neither statement; it
shows, over an arbitrary $`R`, that $`\Delta_\lambda` is a Borel weight vector of weight $`(-c, c)`
and normalizes its diagonal coefficient.

We index these products by the exponents: for $`m : \iota \to \mathbb{N}`,
{forward}`TauCeti.leadingMinorProd` applied to $`R` and $`m` is the product over $`a : \iota` of the
minors on $`\{j \mid j \le a\}` raised to the power $`m(a)`, and its weight at $`j`,
{forward}`TauCeti.leadingMinorWeight` applied to $`m` and $`j`, is $`\sum_{a \ge j} m(a)`, which is
antitone in $`j`. Conversely, every
antitone $`c : \iota \to \mathbb{N}` is the weight of exactly one exponent vector,
{forward}`TauCeti.leadingMinorExponent` applied to $`c`. For {forward_lean}`ι = Fin u` and
$`\lambda = (c_1 \ge \cdots \ge c_u)` the exponents are $`m i = c_i - c_{i+1}` with $`c_{u+1} = 0`
({forward}`TauCeti.leadingMinorExponent_of_covBy` and
{forward}`TauCeti.leadingMinorExponent_of_isMax`).

For a lower triangular $`A` and an upper triangular $`B`, the minor on an initial segment $`p` of
$`X \mapsto A \cdot X \cdot B` is the product of the minors of $`A`, $`X` and $`B` on $`p`. Hence
substitution multiplies a leading minor by the diagonal entries of $`A` and $`B` on that segment,
and $`\Delta_\lambda` by $`\prod_j (A_{jj} B_{jj})^{c_j}`.

## Main definitions

* {forward}`TauCeti.leadingMinorProd` applied to $`R` and $`m`: the product of leading principal
  minors with exponents $`m`.
* {forward}`TauCeti.leadingMinorWeight` applied to $`m`: its weight $`c`, with
  $`c j = \sum_{a \ge j} m a`.
* {forward}`TauCeti.leadingMinorExponent` applied to $`c`: the exponents of the product of weight
  $`c`.

## Main results

* {forward}`Matrix.mvPolynomialSubst_mvPolynomialMinor_of_isLowerTriangular_of_isUpperTriangular`:
  the minor on a down-closed set of indices is a weight vector for the two triangular Borel
  subgroups.
* {forward}`TauCeti.leadingMinorProd_zero`, {forward}`TauCeti.leadingMinorProd_add`,
  {forward}`TauCeti.leadingMinorWeight_zero` and {forward}`TauCeti.leadingMinorWeight_add`:
  $`\Delta_\lambda` and its weight are multiplicative, respectively additive, in the exponents.
* {forward}`TauCeti.leadingMinorWeight_leadingMinorExponent` and
  {forward}`TauCeti.leadingMinorExponent_leadingMinorWeight`: exponents and antitone weights
  correspond bijectively; in particular {forward}`TauCeti.leadingMinorWeight_injective`.
* {forward}`TauCeti.leadingMinorExponent_of_covBy` and
  {forward}`TauCeti.leadingMinorExponent_of_isMax`: for an antitone $`c` the exponents are the
  differences $`c_i - c_{i+1}`, and $`c` itself at a maximal index.
* {forward}`TauCeti.leadingMinorExponent_zero` and {forward}`TauCeti.leadingMinorExponent_add`: on
  partitions the exponents are additive.
* {forward}`TauCeti.leadingMinorProd_leadingMinorExponent_one`: for the partition with all parts
  $`1`, $`\Delta_\lambda` is the determinant of the generic matrix.
* {forward}`TauCeti.map_leadingMinorProd` and {forward}`TauCeti.eval_leadingMinorProd_one`:
  $`\Delta_\lambda` has integer coefficients, and it takes the value $`1` at the identity matrix.
* {forward}`TauCeti.mvPolynomialMatrixRep_leadingMinorProd`: $`(g_1, g_2) \cdot \Delta_\lambda` is
  the multiple of $`\Delta_\lambda` by $`\prod_j ((g_1^{-1})_{jj} \, (g_2)_{jj})^{c_j}` for lower
  triangular $`g_1` and upper triangular $`g_2`;
  {forward}`TauCeti.mvPolynomialMatrixRep_leadingMinorProd_of_unitriangular` (both unipotent
  radicals fix $`\Delta_\lambda`) and
  {forward}`TauCeti.mvPolynomialMatrixRep_diagGL_leadingMinorProd` (the torus acts through the
  weight $`(-c, c)`) are the two halves of this statement.
* {forward}`TauCeti.aeval_leadingMinorProd_mul_mul`: the same weight property for the values of
  $`\Delta_\lambda` at matrices with entries in a commutative $`R`-algebra, with its one-sided forms
  {forward}`TauCeti.aeval_leadingMinorProd_mul_of_isLowerTriangular` and
  {forward}`TauCeti.aeval_leadingMinorProd_mul_of_isUpperTriangular`.
* {forward}`TauCeti.isHomogeneous_leadingMinorProd`: $`\Delta_\lambda` is homogeneous of degree
  $`\sum_j c_j`.
* {forward}`TauCeti.monic_rename_toLex_leadingMinorProd` and
  {forward}`TauCeti.degree_rename_toLex_leadingMinorProd`: for the row-major lexicographic order,
  $`\Delta_\lambda` is monic with leading monomial the diagonal monomial
  $`\prod_j X_{(j, j)}^{c_j}`.
* {forward}`TauCeti.coeff_diag_leadingMinorProd`: the diagonal monomial has coefficient $`1` in
  $`\Delta_\lambda`; in particular $`\Delta_\lambda \ne 0` over a nontrivial ring
  ({forward}`TauCeti.leadingMinorProd_ne_zero`).

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, _p-adic L-functions for unitary groups_,
  Forum Math. Pi 8 (2020), Lemma 4.4.8 and (100).
-/

public section

open MvPolynomial Finset

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]

/-- *Generic minors on initial segments are Borel weight vectors.* For a lower triangular {lean}`A`,
an upper triangular {lean}`B` and a set of indices {lean}`{j | p j}` closed under passing to smaller
indices, substituting $`A \cdot X \cdot B` for the generic matrix multiplies the minor on
{lean}`{j | p j}` by the diagonal entries of {lean}`A` and {lean}`B` on that set. -/
theorem mvPolynomialSubst_mvPolynomialMinor_of_isLowerTriangular_of_isUpperTriangular
    {A B : Matrix ι ι R} (hA : A.IsLowerTriangular) (hB : B.IsUpperTriangular) {p : ι → Prop}
    [DecidablePred p] (hp : ∀ ⦃i j⦄, j ≤ i → p i → p j) :
    mvPolynomialSubst A B
        (mvPolynomialMinor R (Subtype.val : {j // p j} → ι) Subtype.val) =
      (∏ j with p j, A j j * B j j) • mvPolynomialMinor R (Subtype.val : {j // p j} → ι)
        Subtype.val := by
  have hp' : ∀ ⦃i j⦄, id j ≤ id i → p i → p j := hp
  have hval : StrictMono (Subtype.val : {j // p j} → ι) := Subtype.val_strictMono _
  rw [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map,
    mvPolynomialX_map_mvPolynomialSubst, ← toSquareBlockProp_eq_submatrix _ p,
    det_toSquareBlockProp_mul_mul (b := id) (hA.map C) (hB.map C) hp']
  simp only [toSquareBlockProp_eq_submatrix]
  rw [det_of_isLowerTriangular ((A.map C).submatrix Subtype.val Subtype.val)
      fun _ _ h ↦ (hA.map C) (hval h),
    det_of_isUpperTriangular (M := (B.map C).submatrix Subtype.val Subtype.val)
      fun _ _ h ↦ (hB.map C) (hval h), ← prod_subtype_eq_prod_filter,
    subtype_univ]
  simp [smul_eq_C_mul, prod_mul_distrib, mul_right_comm]

end Matrix

namespace TauCeti

open Matrix

/-! ### Products of leading principal minors -/

variable {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]

variable (R) in
/-- The product of leading principal minors of the generic matrix with exponents {lean}`m`: the
product over $`a : \iota` of the minor on the initial segment $`\{j \mid j \le a\}`, raised to the
power $`m(a)`. -/
noncomputable def leadingMinorProd (m : ι → ℕ) : MvPolynomial (ι × ι) R :=
  ∏ a, mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val ^ m a

/-- The defining formula of {name}`TauCeti.leadingMinorProd`. -/
theorem leadingMinorProd_def (m : ι → ℕ) :
    leadingMinorProd R m =
      ∏ a, mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val ^ m a := (rfl)

/-- The weight $`c` of the product of leading principal minors with exponents {lean}`m`:
$`c j = \sum_{a \ge j} m a` is the number of minors in the product, counted with multiplicity, that
involve the {lean}`j`-th row and column. -/
def leadingMinorWeight (m : ι → ℕ) (j : ι) : ℕ :=
  ∑ a with j ≤ a, m a

/-- The defining formula of {name}`TauCeti.leadingMinorWeight`. -/
theorem leadingMinorWeight_def (m : ι → ℕ) (j : ι) :
    leadingMinorWeight m j = ∑ a with j ≤ a, m a := (rfl)

/-- With all exponents zero, the product of leading principal minors is $`1`. -/
@[simp]
theorem leadingMinorProd_zero : leadingMinorProd R (0 : ι → ℕ) = 1 := by
  simp [leadingMinorProd]

/-- Adding exponents multiplies the products of leading principal minors. -/
theorem leadingMinorProd_add (m m' : ι → ℕ) :
    leadingMinorProd R (m + m') = leadingMinorProd R m * leadingMinorProd R m' := by
  simp only [leadingMinorProd, Pi.add_apply, pow_add, prod_mul_distrib]

/-- The products of leading principal minors have integer coefficients: mapping coefficients
along a ring homomorphism sends each to the product with the same exponents over the target. -/
@[simp]
theorem map_leadingMinorProd {S : Type*} [CommRing S] (f : R →+* S) (m : ι → ℕ) :
    MvPolynomial.map f (leadingMinorProd R m) = leadingMinorProd S m := by
  simp [leadingMinorProd, map_mvPolynomialMinor]

/-- The products of leading principal minors take the value $`1` at the identity matrix. -/
@[simp]
theorem eval_leadingMinorProd_one (m : ι → ℕ) :
    eval (fun ij : ι × ι ↦ (1 : Matrix ι ι R) ij.1 ij.2) (leadingMinorProd R m) = 1 := by
  simp [leadingMinorProd, ← aeval_eq_eval, submatrix_one _ Subtype.val_injective]

/-- With all exponents zero, the weight is zero. -/
@[simp]
theorem leadingMinorWeight_zero : leadingMinorWeight (0 : ι → ℕ) = 0 := by
  ext
  simp [leadingMinorWeight]

/-- The weight is additive in the exponents. -/
theorem leadingMinorWeight_add (m m' : ι → ℕ) :
    leadingMinorWeight (m + m') = leadingMinorWeight m + leadingMinorWeight m' := by
  ext
  simp only [leadingMinorWeight, Pi.add_apply, sum_add_distrib]

/-- The weight of a product of leading principal minors is a partition: it decreases along
{lean}`ι`. -/
theorem antitone_leadingMinorWeight (m : ι → ℕ) : Antitone (leadingMinorWeight m) :=
  fun _ _ hij ↦ sum_le_sum_of_subset_of_nonneg
    (fun _ ha ↦ by simpa using hij.trans (by simpa using ha)) fun _ _ _ ↦ Nat.zero_le _

/-- The weight at {lean}`j` is the exponent at {lean}`j` plus the largest weight at a later index
($`0` if there is none). -/
theorem leadingMinorWeight_eq_add_sup (m : ι → ℕ) (j : ι) :
    leadingMinorWeight m j = m j + (univ.filter fun a ↦ j < a).sup (leadingMinorWeight m) := by
  rw [leadingMinorWeight, ← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ j, le_rfl⟩)]
  congr 1
  rw [show (univ.filter fun a ↦ j ≤ a).erase j = univ.filter fun a ↦ j < a by
    ext a
    simp [lt_iff_le_and_ne, ne_comm, and_comm]]
  rcases (univ.filter fun a ↦ j < a).eq_empty_or_nonempty with h | h
  · simp [h]
  -- The later indices form the initial segment from the first of them.
  have hb := min'_mem _ h
  have hseg : (univ.filter fun a ↦ (univ.filter fun a ↦ j < a).min' h ≤ a) =
      univ.filter fun a ↦ j < a := by
    ext a
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact ⟨hb.trans_le, fun ha ↦ min'_le _ _ (by simpa using ha)⟩
  calc ∑ a with j < a, m a = leadingMinorWeight m ((univ.filter fun a ↦ j < a).min' h) := by
        rw [leadingMinorWeight, hseg]
    _ = _ := le_antisymm (le_sup hb)
        (Finset.sup_le fun a ha ↦ antitone_leadingMinorWeight m (min'_le _ _ ha))

/-- The exponents of the product of leading principal minors of weight {lean}`c`: {lean}`c a` minus
the largest value of {lean}`c` at a later index ($`0` if there is none). For an antitone {lean}`c`
indexed by {forward_lean}`Fin u` these are the differences $`c_i - c_{i+1}`, with $`c_{u+1} = 0`. -/
def leadingMinorExponent (c : ι → ℕ) (a : ι) : ℕ :=
  c a - (univ.filter fun b ↦ a < b).sup c

/-- The defining formula of {name}`TauCeti.leadingMinorExponent`. -/
theorem leadingMinorExponent_def (c : ι → ℕ) (a : ι) :
    leadingMinorExponent c a = c a - (univ.filter fun b ↦ a < b).sup c := (rfl)

/-- For an antitone {lean}`c`, the exponent at {lean}`a` is the difference {lean}`c a - c b` with
the successor {lean}`b` of {lean}`a`, as in $`c_i - c_{i+1}`. -/
theorem leadingMinorExponent_of_covBy {c : ι → ℕ} (hc : Antitone c) {a b : ι} (h : a ⋖ b) :
    leadingMinorExponent c a = c a - c b := by
  rw [leadingMinorExponent_def]
  congr 1
  exact le_antisymm (Finset.sup_le fun x hx ↦ hc (h.lt_iff_le_right.1 (mem_filter.1 hx).2))
    (le_sup (f := c) (mem_filter.2 ⟨mem_univ b, h.lt⟩))

/-- At a maximal index the exponent is the weight itself: the convention $`c_{u+1} = 0`. -/
theorem leadingMinorExponent_of_isMax (c : ι → ℕ) {a : ι} (h : IsMax a) :
    leadingMinorExponent c a = c a := by
  simp [leadingMinorExponent_def, filter_eq_empty_iff.2 fun b _ ↦ h.not_lt (b := b)]

/-- Every partition is the weight of a product of leading principal minors: the one with exponents
{lean}`TauCeti.leadingMinorExponent c`. -/
theorem leadingMinorWeight_leadingMinorExponent {c : ι → ℕ} (hc : Antitone c) :
    leadingMinorWeight (leadingMinorExponent c) = c := by
  ext j
  induction j using WellFoundedGT.induction with
  | _ j ih =>
    rw [leadingMinorWeight_eq_add_sup, sup_congr rfl fun b hb ↦ ih b (by simpa using hb),
      leadingMinorExponent_def,
      Nat.sub_add_cancel (Finset.sup_le fun b hb ↦ hc (mem_filter.1 hb).2.le)]

/-- The exponents are recovered from the weight. -/
@[simp]
theorem leadingMinorExponent_leadingMinorWeight (m : ι → ℕ) :
    leadingMinorExponent (leadingMinorWeight m) = m := by
  ext j
  rw [leadingMinorExponent_def, leadingMinorWeight_eq_add_sup m j, Nat.add_sub_cancel]

/-- Products of leading principal minors with different exponents have different weights. -/
theorem leadingMinorWeight_injective :
    Function.Injective (leadingMinorWeight : (ι → ℕ) → ι → ℕ) :=
  Function.LeftInverse.injective leadingMinorExponent_leadingMinorWeight

/-- The zero partition has zero exponents. -/
@[simp]
theorem leadingMinorExponent_zero : leadingMinorExponent (0 : ι → ℕ) = 0 := by
  ext
  simp [leadingMinorExponent_def]

/-- On partitions the exponents are additive. -/
theorem leadingMinorExponent_add {c c' : ι → ℕ} (hc : Antitone c) (hc' : Antitone c') :
    leadingMinorExponent (c + c') = leadingMinorExponent c + leadingMinorExponent c' :=
  leadingMinorWeight_injective <| by
    rw [leadingMinorWeight_add, leadingMinorWeight_leadingMinorExponent hc,
      leadingMinorWeight_leadingMinorExponent hc',
      leadingMinorWeight_leadingMinorExponent (c := c + c') (hc.add hc')]

/-- *The partition with all parts $`1` gives the determinant*: its product of leading principal
minors is the full minor, the determinant of the generic matrix. -/
theorem leadingMinorProd_leadingMinorExponent_one :
    leadingMinorProd R (leadingMinorExponent (1 : ι → ℕ)) = (mvPolynomialX ι ι R).det := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [leadingMinorProd]
  | inr _ =>
    set t := (univ : Finset ι).max' univ_nonempty
    have ht (j : ι) : j ≤ t := le_max' _ _ (mem_univ j)
    rw [leadingMinorProd, prod_eq_single t (fun a _ hat ↦ ?_) (by simp),
      leadingMinorExponent_of_isMax _ fun b _ ↦ ht b, Pi.one_apply, pow_one,
      mvPolynomialMinor_eq_det_submatrix]
    · exact det_submatrix_equiv_self (Equiv.subtypeUnivEquiv ht) _
    · have hle : 1 ≤ (univ.filter fun b ↦ a < b).sup (1 : ι → ℕ) :=
        le_sup (f := (1 : ι → ℕ)) (mem_filter.2 ⟨mem_univ t, (ht a).lt_of_ne hat⟩)
      rw [leadingMinorExponent_def, Pi.one_apply, Nat.sub_eq_zero_of_le hle, pow_zero]

/-- In a product of products over initial segments, each $`x(j)` occurs with exponent
{name}`leadingMinorWeight` applied to {lean}`m` and $`j`, the sum of $`m(a)` over the segments
ending at $`a \ge j`. -/
@[to_additive /-- In a sum of sums over initial segments, each $`x(j)` is counted with multiplicity
{name}`leadingMinorWeight` applied to {lean}`m` and $`j`, the sum of $`m(a)` over the segments
ending at $`a \ge j`. -/]
theorem prod_prod_le_pow_eq_prod_pow_leadingMinorWeight {M : Type*} [CommMonoid M]
    (x : ι → M) (m : ι → ℕ) :
    ∏ a, (∏ j with j ≤ a, x j) ^ m a = ∏ j, x j ^ leadingMinorWeight m j :=
  calc ∏ a, (∏ j with j ≤ a, x j) ^ m a = ∏ a, ∏ j with j ≤ a, x j ^ m a := by
        simp only [prod_pow]
    _ = ∏ j, ∏ a with j ≤ a, x j ^ m a := prod_comm' (by simp)
    _ = ∏ j, x j ^ leadingMinorWeight m j := by
        simp only [prod_pow_eq_pow_sum, leadingMinorWeight]

/-- *Products of leading principal minors are Borel weight vectors.* For a lower triangular
{lean}`A` and an upper triangular {lean}`B`, substituting $`A \cdot X \cdot B` multiplies
$`\Delta_\lambda` by $`\prod_j (A_{jj} B_{jj})^{c_j}`. -/
theorem mvPolynomialSubst_leadingMinorProd {A B : Matrix ι ι R} (hA : A.IsLowerTriangular)
    (hB : B.IsUpperTriangular) (m : ι → ℕ) :
    mvPolynomialSubst A B (leadingMinorProd R m) =
      (∏ j, (A j j * B j j) ^ leadingMinorWeight m j) • leadingMinorProd R m := by
  rw [leadingMinorProd, map_prod, smul_eq_C_mul, ← prod_prod_le_pow_eq_prod_pow_leadingMinorWeight,
    map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [map_pow, mvPolynomialSubst_mvPolynomialMinor_of_isLowerTriangular_of_isUpperTriangular hA hB
    fun _ _ hji hi ↦ hji.trans hi, smul_eq_C_mul, mul_pow, map_pow]

/-- *Products of leading principal minors at a product of matrices.* For a lower triangular
{lean}`L` and an upper triangular {lean}`U` with entries in a commutative {lean}`R`-algebra, the
value of $`\Delta_\lambda` at $`L \cdot Z \cdot U` is $`\prod_j (L_{jj} U_{jj})^{c_j}` times its
value at {lean}`Z`. -/
theorem aeval_leadingMinorProd_mul_mul {S : Type*} [CommRing S] [Algebra R S]
    {L U : Matrix ι ι S} (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (Z : Matrix ι ι S)
    (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ (L * Z * U) ij.1 ij.2) (leadingMinorProd R m) =
      (∏ j, (L j j * U j j) ^ leadingMinorWeight m j) *
        aeval (fun ij : ι × ι ↦ Z ij.1 ij.2) (leadingMinorProd R m) := by
  -- Evaluate the substitution identity over `S` at `Z`; `Δ_λ` has integer coefficients.
  have h := congr(aeval (fun ij : ι × ι ↦ Z ij.1 ij.2)
    $(mvPolynomialSubst_leadingMinorProd hL hU m))
  rw [← map_leadingMinorProd (algebraMap R S)] at h
  simpa [-map_leadingMinorProd, aeval_mvPolynomialSubst, aeval_map_algebraMap] using h

/-- *Products of leading principal minors at a product with a lower triangular left factor.* For a
lower triangular {lean}`L` with entries in a commutative {lean}`R`-algebra, the value of
$`\Delta_\lambda` at $`L \cdot Z` is $`\prod_j L_{jj}^{c_j}` times its value at {lean}`Z`. -/
theorem aeval_leadingMinorProd_mul_of_isLowerTriangular {S : Type*} [CommRing S] [Algebra R S]
    {L : Matrix ι ι S} (hL : L.IsLowerTriangular) (Z : Matrix ι ι S) (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ (L * Z) ij.1 ij.2) (leadingMinorProd R m) =
      (∏ j, L j j ^ leadingMinorWeight m j) *
        aeval (fun ij : ι × ι ↦ Z ij.1 ij.2) (leadingMinorProd R m) := by
  simpa using aeval_leadingMinorProd_mul_mul (R := R) hL blockTriangular_one Z m

/-- *Products of leading principal minors at a product with an upper triangular right factor.* For
an upper triangular {lean}`U` with entries in a commutative {lean}`R`-algebra, the value of
$`\Delta_\lambda` at $`Z \cdot U` is $`\prod_j U_{jj}^{c_j}` times its value at {lean}`Z`. -/
theorem aeval_leadingMinorProd_mul_of_isUpperTriangular {S : Type*} [CommRing S] [Algebra R S]
    {U : Matrix ι ι S} (hU : U.IsUpperTriangular) (Z : Matrix ι ι S) (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ (Z * U) ij.1 ij.2) (leadingMinorProd R m) =
      (∏ j, U j j ^ leadingMinorWeight m j) *
        aeval (fun ij : ι × ι ↦ Z ij.1 ij.2) (leadingMinorProd R m) := by
  simpa using aeval_leadingMinorProd_mul_mul (R := R) blockTriangular_one hU Z m

/-- *The highest weight vectors $`\Delta_\lambda`.* For $`g_1` lower triangular and $`g_2` upper
triangular,
$`(g_1, g_2) \cdot \Delta_\lambda = \prod_j ((g_1^{-1})_{jj} \, (g_2)_{jj})^{c_j} \cdot \Delta_\lambda`.
-/
theorem mvPolynomialMatrixRep_leadingMinorProd {g : GL ι R × GL ι R}
    (h₁ : (g.1 : Matrix ι ι R).IsLowerTriangular) (h₂ : (g.2 : Matrix ι ι R).IsUpperTriangular)
    (m : ι → ℕ) :
    mvPolynomialMatrixRep R ι g (leadingMinorProd R m) =
      (∏ j, ((g.1⁻¹ : GL ι R) j j * g.2 j j) ^ leadingMinorWeight m j) •
        leadingMinorProd R m := by
  rw [mvPolynomialMatrixRep_apply, mvPolynomialSubst_leadingMinorProd ?_ h₂]
  rw [coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h₁

/-- *Both unipotent radicals fix $`\Delta_\lambda`.* A lower unitriangular $`g_1` and an upper
unitriangular $`g_2` fix every product of leading principal minors. -/
theorem mvPolynomialMatrixRep_leadingMinorProd_of_unitriangular {g : GL ι R × GL ι R}
    (h₁ : (g.1 : Matrix ι ι R).IsLowerTriangular) (h₁' : ∀ j, g.1 j j = 1)
    (h₂ : (g.2 : Matrix ι ι R).IsUpperUnitriangular) (m : ι → ℕ) :
    mvPolynomialMatrixRep R ι g (leadingMinorProd R m) = leadingMinorProd R m := by
  have hdiag (j : ι) : (g.1⁻¹ : GL ι R) j j = 1 := by
    rw [coe_units_inv]
    exact inv_apply_diag_of_isLowerTriangular h₁ (h₁' j)
  simp [mvPolynomialMatrixRep_leadingMinorProd h₁ h₂.isUpperTriangular, hdiag, h₂.apply_diag]

/-- *The torus weight of $`\Delta_\lambda`.* The diagonal torus acts on $`\Delta_\lambda` through
the weight $`(-c, c)`:
$`(\operatorname{diag}(t_1), \operatorname{diag}(t_2)) \cdot \Delta_\lambda = \prod_j (t_{1j}^{-1} t_{2j})^{c_j} \cdot \Delta_\lambda`.
-/
theorem mvPolynomialMatrixRep_diagGL_leadingMinorProd (t₁ t₂ : ι → Rˣ) (m : ι → ℕ) :
    mvPolynomialMatrixRep R ι (GeneralLinearGroup.diagonal t₁,
        GeneralLinearGroup.diagonal t₂) (leadingMinorProd R m) =
      (∏ j, (((t₁ j)⁻¹ * t₂ j : Rˣ) : R) ^ leadingMinorWeight m j) • leadingMinorProd R m := by
  rw [mvPolynomialMatrixRep_leadingMinorProd
      (by rw [GeneralLinearGroup.coe_diagonal_apply]; exact blockTriangular_diagonal _)
    (by rw [GeneralLinearGroup.coe_diagonal_apply]; exact blockTriangular_diagonal _),
        ← map_inv GeneralLinearGroup.diagonal t₁]
  simp only [GeneralLinearGroup.coe_diagonal_apply_apply, ite_true, Pi.inv_apply, Units.val_mul]

/-- *$`\Delta_\lambda` is homogeneous of degree $`\sum_j c_j`.* -/
theorem isHomogeneous_leadingMinorProd (m : ι → ℕ) :
    (leadingMinorProd R m).IsHomogeneous (∑ j, leadingMinorWeight m j) := by
  have h := sum_sum_le_nsmul_eq_sum_nsmul_leadingMinorWeight (fun _ ↦ (1 : ℕ)) m
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [← h, leadingMinorProd]
  refine IsHomogeneous.prod _ _ _ fun a _ ↦ ?_
  rw [mul_comm, ← Fintype.card_subtype]
  exact (isHomogeneous_mvPolynomialMinor R _ _).pow _

section Normalization

open MonomialOrder

/- The lexicographic lemmas on minors use the decidable equality of `{j // j ≤ a}` coming from its
linear order; `convert` identifies it with the one used in `leadingMinorProd`. -/

private theorem monic_rename_toLex_mvPolynomialMinor_le (a : ι) : lex.Monic (rename toLex
    (mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val)) := by
  have hval : StrictMono (Subtype.val : {j // j ≤ a} → ι) := Subtype.val_strictMono _
  convert monic_rename_toLex_mvPolynomialMinor R hval hval

private theorem degree_rename_toLex_mvPolynomialMinor_le [Nontrivial R] (a : ι) :
    lex.degree (rename toLex (mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val)) =
      ∑ j with j ≤ a, Finsupp.single (toLex (j, j)) 1 := by
  rw [sum_subtype (p := fun j ↦ j ≤ a) (F := inferInstance) _ (by simp)]
  have hval : StrictMono (Subtype.val : {j // j ≤ a} → ι) := Subtype.val_strictMono _
  convert degree_rename_toLex_mvPolynomialMinor R hval hval

/-- For the row-major lexicographic order on the variables, $`\Delta_\lambda` is monic. -/
theorem monic_rename_toLex_leadingMinorProd (m : ι → ℕ) :
    lex.Monic (rename toLex (leadingMinorProd R m)) := by
  rw [leadingMinorProd, map_prod]
  exact Monic.prod fun a _ ↦ by
    rw [map_pow]
    exact (monic_rename_toLex_mvPolynomialMinor_le a).pow

/-- For the row-major lexicographic order on the variables, the leading monomial of
$`\Delta_\lambda` is the diagonal monomial $`\prod_j X_{(j, j)}^{c_j}`. -/
theorem degree_rename_toLex_leadingMinorProd [Nontrivial R] (m : ι → ℕ) :
    lex.degree (rename toLex (leadingMinorProd R m)) =
      ∑ j, Finsupp.single (toLex (j, j)) (leadingMinorWeight m j) := by
  have hnil (a : ι) : ¬IsNilpotent (lex.leadingCoeff (rename toLex
      (mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val))) := by
    rw [(monic_rename_toLex_mvPolynomialMinor_le a).leadingCoeff_eq_one]
    exact not_isNilpotent_one
  rw [leadingMinorProd, map_prod, degree_prod_of_regular fun a _ ↦ by
    rw [map_pow, (monic_rename_toLex_mvPolynomialMinor_le a).pow.leadingCoeff_eq_one]
    exact isRegular_one]
  simp_rw [map_pow, degree_pow_of_not_isNilpotent _ (hnil _),
    degree_rename_toLex_mvPolynomialMinor_le, sum_sum_le_nsmul_eq_sum_nsmul_leadingMinorWeight,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- *Normalization of $`\Delta_\lambda`.* The diagonal monomial $`\prod_j X_{(j, j)}^{c_j}` occurs
in the product of leading principal minors with coefficient $`1`. -/
theorem coeff_diag_leadingMinorProd (m : ι → ℕ) :
    (leadingMinorProd R m).coeff (∑ j, Finsupp.single (j, j) (leadingMinorWeight m j)) = 1 := by
  nontriviality R
  rw [← coeff_rename_mapDomain toLex toLex.injective, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
  rw [← degree_rename_toLex_leadingMinorProd (R := R)]
  exact (monic_rename_toLex_leadingMinorProd m).coeff_degree

/-- Over a nontrivial ring, the products of leading principal minors are nonzero. -/
theorem leadingMinorProd_ne_zero [Nontrivial R] (m : ι → ℕ) : leadingMinorProd R m ≠ 0 :=
  fun h ↦ by simpa [h] using coeff_diag_leadingMinorProd (R := R) m

end Normalization

end TauCeti
