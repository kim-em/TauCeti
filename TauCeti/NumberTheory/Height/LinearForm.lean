/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.Height.Affine
public import TauCeti.NumberTheory.Height.Basic
public import TauCeti.NumberTheory.Height.FundamentalInequality

import all Mathlib.NumberTheory.Height.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights of values of linear forms and of determinants

The value $`\sum_i a_i x_i` of a linear form and the determinant of a matrix are not homogeneous of
degree zero in their arguments: scaling the coefficient tuple $`a` by $`c` multiplies the value by
$`c` but leaves the projective height {name}`Height.mulHeight` of $`a` unchanged. So no bound on the
height of such a value in terms of projective heights can hold
({forward}`Height.exists_not_mulHeight₁_det_le` records this for determinants). The bounds that do
hold use the affine height {name}`Height.mulHeightAff`, whose local factor at a place $`v` is
$`\max(\sup_i v(x_i), 1)`.

The affine bounds come from one estimate, {forward}`Height.mulHeight₁_sum_le_prod_mulHeightAff`: if
every term of a finite sum is bounded, at every absolute value, by the product of the affine local
factors of a fixed family of tuples, then the height of the sum is at most
$`\#s^{\operatorname{totalWeight}(K)}` times the product of the affine heights of the tuples. The
factor $`\#s` is paid only at the archimedean places; at the nonarchimedean places the ultrametric
inequality makes it disappear. It is in turn an instance of the local-to-global bound
{forward}`Height.mulHeight₁_le_pow_mul_prod_mulHeightAff`: local bounds by $`C` times the affine
local factors at the archimedean places, and by the affine local factors alone at the nonarchimedean
places, give the height bound with constant $`C^{\operatorname{totalWeight}(K)}`.

A scale-invariant alternative divides a product of coordinates by the linear-form value:
{forward}`Height.mulHeight₁_mul_div_sum_mul_le` bounds the height of $`a_i x_j / \sum_k a_k x_k` by
$`\operatorname{card}(\iota)^{\operatorname{totalWeight}(K)} \cdot H(a) \cdot H(x)`. At a
number-field place, this gives local Liouville bounds comparing the product of the sup norms of $`a`
and $`x` with the absolute value of the form. At an infinite place both local quantities are raised
to its multiplicity. The same global constant is necessary even at a finite place, since the height
still uses the infinite places. These bounds compare local factors of Plücker coordinates with their
projective height in height estimates for subspaces.

## Main results

* {forward}`Height.mulHeight₁_sum_mul_le`, {forward}`Height.logHeight₁_sum_mul_le`: the height of
  the value of a linear form is at most
  $`\operatorname{card}(\iota)^{\operatorname{totalWeight}(K)} \cdot
  (\operatorname{mulHeightAff}(a) \cdot \operatorname{mulHeightAff}(x))`.
* {forward}`Height.exists_mulHeight₁_sum_mul_eq`: over $`\mathbb{Q}` the constant
  $`\operatorname{card}(\iota)^{\operatorname{totalWeight}(K)}` is attained, by $`a = x = 1`, for
  every nonempty finite $`\iota`.
* {forward}`Matrix.mulHeight₁_det_le`, {forward}`Matrix.logHeight₁_det_le`: the height of a
  determinant is at most $`(\operatorname{card} n)!^{\operatorname{totalWeight}(K)}` times the
  product of the affine heights of the columns, by the Leibniz expansion;
  {forward}`Matrix.mulHeight₁_det_le_mulHeightAff_pow` and
  {forward}`Matrix.logHeight₁_det_le_logHeightAff` bound it by the affine height of all the entries.
* {forward}`Height.exists_not_mulHeight₁_det_le`: the determinant is not bounded by any multiple of
  the projective height of the entries, already for $`1 \times 1` matrices over $`\mathbb{Q}`.
* {forward}`NumberField.InfinitePlace.iSup_mul_iSup_pow_mult_le` and
  {forward}`NumberField.FinitePlace.iSup_mul_iSup_le`: local Liouville bounds for linear-form
  values.

## Implementation notes

The global step needs the finiteness of the multiplicative support of the nonarchimedean local
factors $`\max(v(x), 1)` of {name}`Height.mulHeight₁`, which Mathlib proves by the private
{tactic}`fun_prop` lemma
{name (scope := "Mathlib.NumberTheory.Height.Basic")}`Height.hasFiniteMulSupport_max_nonarchAbsVal`
in {module}`Mathlib.NumberTheory.Height.Basic`; it is reached by {lit}`import all`, as Mathlib's own
{module}`Mathlib.NumberTheory.Height.MvPolynomial` does. The affine counterpart is the public
{name}`Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal`.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press,
  2006, §1.5 (Proposition 1.5.15), §1.6, and §7.5 (the local value estimates used in
  Lemma 7.5.21).
* The affine-height statements follow
  [ArithmeticHeights/LinearForm.lean](https://github.com/rwst/Subspace-Theorems/blob/ad93117/ArithmeticHeights/LinearForm.lean)
  and
  [ArithmeticHeights/Matrix.lean](https://github.com/rwst/Subspace-Theorems/blob/ad93117/ArithmeticHeights/Matrix.lean)
  of [rwst/Subspace-Theorems](https://github.com/rwst/Subspace-Theorems)
  ([commit ad93117][commit-ad93117], Apache 2.0); the proofs here are local, term by term, and do
  not go through a tuple sum bound.

[commit-ad93117]: https://github.com/rwst/Subspace-Theorems/commit/ad93117
-/

public section

open Finset Real

namespace Height

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}

/-- *Local-to-global bound.* Let $`y : \kappa \to \iota \to K` be a finite family of tuples and
$`C \ge 1`. If $`v(z) \le C \cdot \prod_k \max(\sup_i v(y_k(i)), 1)` at every archimedean absolute
value $`v` and $`v(z) \le \prod_k \max(\sup_i v(y_k(i)), 1)` at every nonarchimedean one, then the
height of {lean}`z` is at most {lean}`C ^ totalWeight K` times the product of the affine heights of
the tuples $`y_k`. -/
theorem mulHeight₁_le_pow_mul_prod_mulHeightAff {κ : Type*} [Fintype κ] [Finite ι] {C : ℝ}
    (hC : 1 ≤ C) (z : K) (y : κ → ι → K)
    (harch : ∀ v ∈ archAbsVal, v z ≤ C * ∏ k, max (⨆ i, v (y k i)) 1)
    (hnonarch : ∀ v ∈ nonarchAbsVal, v z ≤ ∏ k, max (⨆ i, v (y k i)) 1) :
    mulHeight₁ z ≤ C ^ totalWeight K * ∏ k, mulHeightAff (y k) := by
  -- `M v` is the product of the affine local factors at `v`; it is at least `1`.
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ k, max (⨆ i, v (y k i)) 1
  have hM1 (v : AbsoluteValue K ℝ) : 1 ≤ M v :=
    one_le_prod₀ fun _ _ ↦ le_max_right _ _
  -- Split both sides place by place, and absorb `C ^ totalWeight K` into the archimedean product
  -- as one factor `C` per archimedean place.
  simp only [mulHeight₁_eq, prod_mulHeightAff_eq, totalWeight]
  rw [← Multiset.prod_replicate, ← Multiset.map_const, ← mul_assoc, ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ zero_le_one.trans (le_max_right _ _))
      fun v hv ↦ max_le (harch v hv) (one_le_mul_of_one_le_of_one_le hC (hM1 v))
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ zero_le_one.trans (le_max_right _ _))
      (Function.HasFiniteMulSupport.prod (fun k ↦ hasFiniteMulSupport_max_iSup_nonarchAbsVal (y k))
        univ)
      fun v ↦ max_le (hnonarch v v.prop) (hM1 v)

/-- *Local-to-global bound for sums.* Let $`y : \kappa \to \iota \to K` be a finite family of
tuples, and let every term $`t(a)`, $`a \in s`, of a nonempty finite sum satisfy
$`v(t(a)) \le \prod_k \max(\sup_i v(y_k(i)), 1)` at every absolute value $`v`. Then the height of
the sum is at most {lean}`#s ^ totalWeight K` times the product of the affine heights of the tuples
$`y_k`. -/
theorem mulHeight₁_sum_le_prod_mulHeightAff {α κ : Type*} [Fintype κ] [Finite ι]
    {s : Finset α} (hs : s.Nonempty) (t : α → K) (y : κ → ι → K)
    (ht : ∀ v : AbsoluteValue K ℝ, ∀ a ∈ s, v (t a) ≤ ∏ k, max (⨆ i, v (y k i)) 1) :
    mulHeight₁ (∑ a ∈ s, t a) ≤ #s ^ totalWeight K * ∏ k, mulHeightAff (y k) := by
  refine mulHeight₁_le_pow_mul_prod_mulHeightAff (by exact_mod_cast hs.card_pos) _ y
    (fun v _ ↦ ?_) fun v hv ↦ ?_
  -- At an arbitrary place the triangle inequality costs the factor `#s`.
  · calc v (∑ a ∈ s, t a) ≤ ∑ a ∈ s, v (t a) := v.sum_le _ _
      _ ≤ ∑ _a ∈ s, ∏ k, max (⨆ i, v (y k i)) 1 := sum_le_sum (ht v)
      _ = #s * ∏ k, max (⨆ i, v (y k i)) 1 := by rw [sum_const, nsmul_eq_mul]
  -- At a nonarchimedean place the ultrametric inequality removes it.
  · exact ((isNonarchimedean v hv).apply_sum_le_sup hs).trans (sup'_le hs _ (ht v))

/-! ### The value of a linear form -/

/-- *The height of the value of a linear form.* The height of {lean}`∑ i, a i * x i` is at most
{lean}`Nat.card ι ^ totalWeight K` times the product of the affine heights of the coefficient tuple
{lean}`a` and of the point {lean}`x`.

The heights on the right have to be affine: scaling {lean}`a` by $`c` multiplies the value by $`c`
and leaves the projective height {lean}`mulHeight a` unchanged. The constant is attained over
$`\mathbb{Q}` ({forward}`Height.exists_mulHeight₁_sum_mul_eq`). -/
theorem mulHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    mulHeight₁ (∑ i, a i * x i) ≤
      Nat.card ι ^ totalWeight K * (mulHeightAff a * mulHeightAff x) := by
  have key := mulHeight₁_sum_le_prod_mulHeightAff univ_nonempty (fun i ↦ a i * x i) ![a, x]
    fun v i _ ↦ by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
      gcongr
      · exact le_max_of_le_left (Finite.le_ciSup_of_le i le_rfl)
      · exact le_max_of_le_left (Finite.le_ciSup_of_le i le_rfl)
  simpa [Fin.prod_univ_two, Nat.card_eq_fintype_card] using key

/-- The logarithmic form of {name}`Height.mulHeight₁_sum_mul_le`. It needs no nonemptiness
hypothesis, thanks to the junk value {lean}`log 0 = 0`. -/
theorem logHeight₁_sum_mul_le [Fintype ι] (a x : ι → K) :
    logHeight₁ (∑ i, a i * x i) ≤
      totalWeight K * log (Nat.card ι) + (logHeightAff a + logHeightAff x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [univ_eq_empty, sum_empty, logHeight₁_zero]
    have := logHeightAff_nonneg a
    have := logHeightAff_nonneg x
    simp only [Nat.card_of_isEmpty, CharP.cast_eq_zero, log_zero, mul_zero, zero_add]
    positivity
  simp only [logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  have hcard : (0 : ℝ) < Nat.card ι := by exact_mod_cast Nat.card_pos
  rw [← log_pow, ← log_mul (mulHeightAff_ne_zero a) (mulHeightAff_ne_zero x),
    ← log_mul (by positivity) (mul_ne_zero (mulHeightAff_ne_zero a) (mulHeightAff_ne_zero x))]
  exact log_le_log (mulHeight₁_pos _) (mulHeight₁_sum_mul_le a x)

/-- *The constant of {name}`Height.mulHeight₁_sum_mul_le` is sharp.* Over $`\mathbb{Q}`, for every
nonempty finite {lean}`ι`, the tuples $`a = x = 1` have affine height $`1` while the value
$`\sum_i a_i x_i` is {lean}`Nat.card ι`, of height {lean}`Nat.card ι = Nat.card ι ^ totalWeight ℚ`.
-/
theorem exists_mulHeight₁_sum_mul_eq [Fintype ι] [Nonempty ι] :
    ∃ a x : ι → ℚ, mulHeight₁ (∑ i, a i * x i) =
      Nat.card ι ^ totalWeight ℚ * (mulHeightAff a * mulHeightAff x) := by
  refine ⟨1, 1, ?_⟩
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  simp [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Rat.mulHeight₁_natCast]

/-- The height of a product of two coordinates divided by the value of the corresponding linear form
is at most {lean}`(Fintype.card ι : ℝ) ^ totalWeight K` times the product of the projective heights.
The denominator may vanish, with division interpreted as totalized division. -/
theorem mulHeight₁_mul_div_sum_mul_le [Fintype ι] (a x : ι → K) (i j : ι) :
    mulHeight₁ (a i * x j / ∑ k, a k * x k) ≤
      (Fintype.card ι : ℝ) ^ totalWeight K * (mulHeight a * mulHeight x) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcard) (one_le_mulHeight x)
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcard) (one_le_mulHeight a)
  -- Append the value of the form to the multiplication table. Its local sup norm grows
  -- by at most `card ι` at archimedean places, and not at all at nonarchimedean places.
  let t : ι × ι → K := fun p ↦ a p.1 * x p.2
  let y : Option (ι × ι) → K := fun o ↦ o.elim (∑ k, a k * x k) t
  have hdiag (v : AbsoluteValue K ℝ) (k : ι) :
      v (a k * x k) ≤ ⨆ p, v (t p) :=
    Finite.le_ciSup (fun p ↦ v (t p)) (k, k)
  have hheight : mulHeight y ≤ (Fintype.card ι : ℝ) ^ totalWeight K * mulHeight t := by
    refine (mulHeight_le_of_forall_iSup_le t y hcard (p := 1) ?_ ?_).trans_eq
      (by rw [pow_one])
    · intro v _
      simp only [pow_one]
      refine Real.iSup_le (fun o ↦ ?_)
        (mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg fun p ↦ v.nonneg (t p)))
      cases o with
      | none =>
        exact (v.sum_le _ _).trans (by
          simpa only [sum_const, card_univ, nsmul_eq_mul] using
            Finset.sum_le_sum (s := univ) fun k _ ↦ hdiag v k)
      | some p =>
        exact (Finite.le_ciSup (fun p ↦ v (t p)) p).trans
          (le_mul_of_one_le_left (Real.iSup_nonneg fun p ↦ v.nonneg _) hcard)
    · intro v hv
      simp only [pow_one]
      refine Real.iSup_le (fun o ↦ ?_) (Real.iSup_nonneg fun p ↦ v.nonneg _)
      cases o with
      | none => exact ((AdmissibleAbsValues.isNonarchimedean v hv).apply_sum_le_sup
          univ_nonempty).trans (Finset.sup'_le _ _ fun k _ ↦ hdiag v k)
      | some p => exact Finite.le_ciSup (fun p ↦ v (t p)) p
  calc
    _ ≤ mulHeight y := mulHeight₁_div_le_mulHeight y (some (i, j)) none
    _ ≤ _ := by simpa only [t, mulHeight_fun_mul_eq ha hx] using hheight

end Height

/-! ### Local Liouville bounds -/

namespace NumberField

open Height

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- *Local Liouville inequality for a linear form at an infinite place.* The product of the two
local sup norms, raised to {lean}`v.mult`, is bounded by the local value of the form raised to
{lean}`v.mult`, times $`\operatorname{card}(\iota)^{[K : \mathbb{Q}]}` and the product of the
projective heights. The constant and the projective heights are not raised to {lean}`v.mult`. -/
theorem InfinitePlace.iSup_mul_iSup_pow_mult_le (v : InfinitePlace K) (a x : ι → K)
    (hz : ∑ i, a i * x i ≠ 0) :
    ((⨆ i, v (a i)) * ⨆ i, v (x i)) ^ v.mult ≤
      (Fintype.card ι : ℝ) ^ Module.finrank ℚ K * (mulHeight a * mulHeight x) *
        v (∑ i, a i * x i) ^ v.mult := by
  classical
  obtain ⟨k, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ v (a i))
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ v (x j))
  have h := (v.max_apply_one_pow_mult_le_mulHeight₁
    (a i * x j / ∑ k, a k * x k)).trans (mulHeight₁_mul_div_sum_mul_le a x i j)
  rw [NumberField.totalWeight_eq_finrank] at h
  have hlocal : (v (a i) * v (x j) / v (∑ k, a k * x k)) ^ v.mult ≤
      (Fintype.card ι : ℝ) ^ Module.finrank ℚ K * (mulHeight a * mulHeight x) := by
    exact (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans (by
      simpa only [map_div₀, map_mul] using h)
  rw [← hi, ← hj]
  rw [div_pow] at hlocal
  exact (div_le_iff₀ (pow_pos (InfinitePlace.pos_iff.mpr hz) _)).mp hlocal

/-- *Local Liouville inequality for a linear form at a finite place.* The constant
$`\operatorname{card}(\iota)^{[K : \mathbb{Q}]}` remains present, since the global height still uses
the infinite places. -/
theorem FinitePlace.iSup_mul_iSup_le (v : FinitePlace K) (a x : ι → K)
    (hz : ∑ i, a i * x i ≠ 0) :
    (⨆ i, v (a i)) * ⨆ i, v (x i) ≤
      (Fintype.card ι : ℝ) ^ Module.finrank ℚ K * (mulHeight a * mulHeight x) *
        v (∑ i, a i * x i) := by
  classical
  obtain ⟨k, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ v (a i))
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ v (x j))
  have h := (le_max_left _ _).trans ((v.max_apply_one_le_mulHeight₁
    (a i * x j / ∑ k, a k * x k)).trans (mulHeight₁_mul_div_sum_mul_le a x i j))
  rw [NumberField.totalWeight_eq_finrank, map_div₀, map_mul] at h
  rw [← hi, ← hj]
  exact (div_le_iff₀ (FinitePlace.pos_iff.mpr hz)).mp h

end NumberField

/-! ### The determinant -/

namespace Matrix

open Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {n : Type*} [Fintype n] [DecidableEq n]

/-- *The height of a determinant.* The height of {lean}`A.det` is at most
{lean}`(Nat.card n).factorial ^ totalWeight K` times the product of the affine heights of the
columns of {lean}`A`.
This is the Leibniz expansion: the determinant is a sum of {lean}`(Nat.card n).factorial` signed
products, each taking one entry from every column.

The heights of the columns have to be affine: $`A \mapsto c \cdot A` fixes the projective height of
the entries and multiplies the determinant by $`c^{\operatorname{card}(n)}` (see
{forward}`Height.exists_not_mulHeight₁_det_le`). -/
theorem mulHeight₁_det_le (A : Matrix n n K) :
    mulHeight₁ A.det ≤
      (Nat.card n).factorial ^ totalWeight K * ∏ j, mulHeightAff fun i ↦ A i j := by
  rw [det_apply]
  have key := mulHeight₁_sum_le_prod_mulHeightAff univ_nonempty
    (fun σ : Equiv.Perm n ↦ Equiv.Perm.sign σ • ∏ j, A (σ j) j) (fun j i ↦ A i j)
    fun v σ _ ↦ by
      rw [v.map_units_int_smul, map_prod]
      gcongr with j
      exact le_max_of_le_left (Finite.le_ciSup_of_le (σ j) le_rfl)
  simpa [Fintype.card_perm, Nat.card_eq_fintype_card] using key

/-- The logarithmic form of {name}`Matrix.mulHeight₁_det_le`. -/
theorem logHeight₁_det_le (A : Matrix n n K) :
    logHeight₁ A.det ≤
      totalWeight K * log (Nat.card n).factorial + ∑ j, logHeightAff fun i ↦ A i j := by
  simp only [logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  rw [← log_pow, ← log_prod fun _ _ ↦ mulHeightAff_ne_zero _,
    ← log_mul (by positivity) (prod_ne_zero_iff.mpr fun _ _ ↦ mulHeightAff_ne_zero _)]
  exact log_le_log (mulHeight₁_pos _) (mulHeight₁_det_le A)

/-- The height of a determinant against the affine height of the tuple of all entries:
{lean}`mulHeight₁ A.det` is at most {lean}`(Nat.card n).factorial ^ totalWeight K` times
{lean}`mulHeightAff (fun p : n × n ↦ A p.1 p.2) ^ Nat.card n`. -/
theorem mulHeight₁_det_le_mulHeightAff_pow (A : Matrix n n K) :
    mulHeight₁ A.det ≤ (Nat.card n).factorial ^ totalWeight K *
      mulHeightAff (fun p : n × n ↦ A p.1 p.2) ^ Nat.card n := by
  refine (mulHeight₁_det_le A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Nat.card_eq_fintype_card, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ (mulHeightAff_pos _).le) fun j _ ↦
    mulHeightAff_comp_le (fun i ↦ (i, j)) (fun p : n × n ↦ A p.1 p.2)

/-- The logarithmic form of {name}`Matrix.mulHeight₁_det_le_mulHeightAff_pow`. -/
theorem logHeight₁_det_le_logHeightAff (A : Matrix n n K) :
    logHeight₁ A.det ≤ totalWeight K * log (Nat.card n).factorial +
      Nat.card n * logHeightAff fun p : n × n ↦ A p.1 p.2 := by
  simp only [logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  rw [← log_pow, ← log_pow, ← log_mul (by positivity) (pow_ne_zero _ (mulHeightAff_ne_zero _))]
  exact log_le_log (mulHeight₁_pos _) (mulHeight₁_det_le_mulHeightAff_pow A)

end Matrix

namespace Height

/-- *The determinant is not bounded by the projective height of the entries.* For every constant
{lean}`C` some $`1 \times 1` matrix over $`\mathbb{Q}` violates
$`\operatorname{mulHeight}_1(\det A) \le C \cdot \operatorname{mulHeight}(\operatorname{entries}(A))`:
a single entry has projective height $`1`, while the determinant is that entry. This is why
{name}`Matrix.mulHeight₁_det_le` uses affine heights. -/
theorem exists_not_mulHeight₁_det_le (C : ℝ) :
    ∃ A : Matrix (Fin 1) (Fin 1) ℚ,
      ¬ mulHeight₁ A.det ≤ C * mulHeight fun p : Fin 1 × Fin 1 ↦ A p.1 p.2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨!![((m + 1 : ℕ) : ℚ)], ?_⟩
  rw [Matrix.det_unique, mulHeight_eq_one_of_subsingleton, mul_one, not_le]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Rat.mulHeight₁_natCast]
  push_cast
  linarith

/-! ### Examples -/

/-- Over `ℚ`, the linear form with coefficients `![1, 1]` at the point `![1, 1]` takes the value
`2`, of height `2 = 2 ^ totalWeight ℚ * 1 * 1`: the constant of `Height.mulHeight₁_sum_mul_le`
is attained. -/
example :
    mulHeight₁ (∑ i, (![1, 1] : Fin 2 → ℚ) i * (![1, 1] : Fin 2 → ℚ) i) = 2 ∧
      (2 : ℝ) ^ totalWeight ℚ * (mulHeightAff (![1, 1] : Fin 2 → ℚ) *
        mulHeightAff (![1, 1] : Fin 2 → ℚ)) = 2 := by
  have h11 : (![1, 1] : Fin 2 → ℚ) = 1 := by
    ext i
    fin_cases i <;> rfl
  have h2 : mulHeight₁ (2 : ℚ) = 2 := by exact_mod_cast Rat.mulHeight₁_natCast 2
  refine ⟨?_, ?_⟩
  · norm_num [Fin.sum_univ_two, h2]
  · simp [h11, NumberField.totalWeight_eq_finrank]

end Height
