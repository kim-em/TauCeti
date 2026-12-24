/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Four-twist multiplicity weights of square-zero pseudoholomorphic tori

In Taubes's count of embedded pseudoholomorphic curves in a symplectic four-manifold, an embedded
square-zero torus $`C` may appear in a curve configuration with any positive multiplicity $`m`. The
contribution of $`C` with multiplicity $`m` is the integer $`[t^m] f_{\sigma, i}`, the $`m`-th
coefficient of one of eight integral power series. The label $`(\sigma, i)` is read off from the
four normal operators of $`C` twisted by the real sign characters $`\pi_1(C) \to \{\pm 1\}`:
$`\sigma` is the determinant sign of the untwisted operator and $`i \in \{0, 1, 2, 3\}` counts the
negative signs among the three nontrivially twisted operators. The series are

* $`f_{+,0} = 1 / (1 - t)`, $`f_{+,1} = 1 + t`, $`f_{+,2} = (1 + t) / (1 + t^2)`,
  $`f_{+,3} = (1 + t) (1 - t^2) / (1 + t^2)`,
* $`f_{-,i} = 1 / f_{+,i}`.

Each has constant term $`1`, so the divisions take place in the unit group of $`\mathbb{Z}[[X]]`,
using the inverse {name}`PowerSeries.invOfUnit`. For a finite family of pairwise disjoint tori the
total weight of the configurations with total multiplicity $`n` is the $`n`-th coefficient of the
product of their local series, which {forward}`TauCeti.coeff_prod_torusWeightSeries` expands as a
sum of products of local weights.

On the homology ray of a primitive square-zero class $`A_0`, a torus of class $`m \cdot A_0` enters
with its local series evaluated at $`t^m`. The ray series
$`\prod_C f_{\operatorname{label}(C)}(t^{m_C})` of a family of such tori, with finitely many tori in
each class, is an infinite product in the coefficientwise topology
({name}`PowerSeries.WithPiTopology.instTopologicalSpace`); each of its coefficients is computed by
a finite cutoff and expands as a sum over the configurations of these tori of the given total
class. A configuration of total class $`n \cdot A_0` from a finite family $`s` of tori,
the torus $`c` having class $`m c \cdot A_0`, is a multiplicity assignment $`l`
in the weighted antidiagonal {name}`Finset.weightedFinsuppAntidiag` of $`s`, $`m` and $`n`, that is,
supported in $`s` with $`\sum_{c \in s} m(c) \cdot l(c) = n`. The expansion, cutoff and infinite
product hold for any family of power series in place of the local series
({name}`PowerSeries.coeff_prod_expand`, {name}`PowerSeries.coeff_prod_expand_of_subset`,
{name}`PowerSeries.coeff_tprod_expand`), and are specialised here to the tori.

Along a generic path of almost complex structures, tori are born and die in pairs of opposite
determinant signs, and they undergo period doubling, in which one nontrivially twisted operator
changes sign while a torus in twice the class appears or disappears. The local series satisfy the
corresponding identities, so the ray series is unchanged by these changes of the family of tori.

This file constructs only this series data and its coefficients; it assumes no geometric
regularity and gives no curve-count interpretation.

## Main declarations

* {forward_lean}`TauCeti.torusWeightSeries σ i`: the local series $`f_{\sigma, i}`, where
  {forward_lean}`σ = true` stands for a positive determinant sign and {forward_lean}`σ = false` for
  a negative one.
* {forward_lean}`TauCeti.torusWeight σ i m`: the local weight
  $`w_{\sigma, i}(m) = [t^m] f_{\sigma, i}`. The simp lemma {forward}`TauCeti.torusWeight_def`
  reduces it to the coefficient, so the closed forms below apply to it directly.
* {forward}`TauCeti.coeff_prod_torusWeightSeries`: the weight of a finite configuration of tori with
  total multiplicity $`n` is the sum, over all distributions of $`n` among the tori, of the products
  of the local weights.
* {forward}`TauCeti.torusWeightSeries_not_mul`, {forward}`TauCeti.isUnit_torusWeightSeries`: the
  series of opposite sign and equal index are mutually inverse units.
* {forward}`TauCeti.torusWeightSeries_true_zero`, {forward}`TauCeti.torusWeightSeries_true_one`,
  {forward}`TauCeti.torusWeightSeries_true_two_mul`,
  {forward}`TauCeti.torusWeightSeries_true_three_mul`,
  {forward}`TauCeti.torusWeightSeries_false_zero`,
  {forward}`TauCeti.torusWeightSeries_false_one_mul`,
  {forward}`TauCeti.torusWeightSeries_false_two_mul`,
  {forward}`TauCeti.torusWeightSeries_false_three_mul`: the rational-function identities
  characterizing the eight series.
* {forward}`TauCeti.coeff_torusWeightSeries_true_two`,
  {forward}`TauCeti.coeff_torusWeightSeries_true_three`,
  {forward}`TauCeti.coeff_torusWeightSeries_false_one`,
  {forward}`TauCeti.coeff_torusWeightSeries_false_two`,
  {forward}`TauCeti.coeff_torusWeightSeries_false_three`: closed forms for the multiplicity weights
  of the five series that are neither polynomials nor {lean}`(PowerSeries.mk 1 : PowerSeries ℤ)`.
* {forward}`TauCeti.coeff_one_torusWeightSeries`: a torus taken once has weight $`\pm1`, the sign of
  its determinant.
* {forward}`TauCeti.torusWeightSeries_castSucc`, {forward}`TauCeti.torusWeightSeries_succ`: the
  period-doubling identities $`f_{\sigma, i}(t) = f_{\sigma, i + 1}(t) f_{\sigma, i \% 2}(t^2)` and
  $`f_{\sigma, i + 1}(t) = f_{\sigma, i}(t) f_{\lnot\sigma, i \% 2}(t^2)`.
* {forward_lean}`TauCeti.rayTorusWeightSeries s m σ i`: the ray series
  $`\prod_{c \in s} f_{\sigma(c), i(c)}(t^{m(c)})` of a finite family of tori;
  {forward}`TauCeti.constantCoeff_rayTorusWeightSeries` gives its constant term.
* {forward}`TauCeti.coeff_rayTorusWeightSeries`: the independent-component expansion of the
  coefficients of the ray series as sums over configurations of products of local weights.
* {forward}`TauCeti.coeff_rayTorusWeightSeries_of_subset`: tori of class larger than $`n \cdot A_0`
  do not affect the $`n`-th coefficient.
* {forward}`TauCeti.rayTorusWeightSeries_insert_insert`,
  {forward}`TauCeti.rayTorusWeightSeries_insert_eq_update_castSucc`,
  {forward}`TauCeti.rayTorusWeightSeries_insert_eq_update_succ`: the ray series is unchanged by the
  birth and death of a pair of tori and by period doubling.
* {forward}`TauCeti.multipliable_expand_torusWeightSeries`,
  {forward}`TauCeti.coeff_tprod_expand_torusWeightSeries`: the infinite ray product over a family
  with finitely many tori in each class exists, and its coefficients are those of finite cutoffs.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open PowerSeries

namespace TauCeti

/-- The positive-sign local series $`f_{+, i}`, written with the actual inverse of the unit
$`1 + X^2`. -/
private noncomputable def positiveSeries : Fin 4 → ℤ⟦X⟧
  | 0 => mk 1
  | 1 => 1 + X
  | 2 => (1 + X) * invOfUnit (1 + X ^ 2) 1
  | 3 => (1 + X) * (1 - X ^ 2) * invOfUnit (1 + X ^ 2) 1

/-- The local multiplicity series $`f_{\sigma, i} \in \mathbb{Z}[[X]]` attached to an embedded
square-zero pseudoholomorphic torus with determinant sign {lean}`σ` ({name}`true` for $`+`,
{name}`false` for $`-`) and with {lean}`i` negative signs among its three nontrivially twisted
normal operators. The positive series are $`1 / (1 - X)`, $`1 + X`, $`(1 + X) / (1 + X^2)` and
$`(1 + X) (1 - X^2) / (1 + X^2)`, and each negative series is the inverse of the positive series
with the same index. The weight of the torus with multiplicity $`m` is the coefficient
{forward_lean}`coeff m (torusWeightSeries σ i)`. -/
noncomputable def torusWeightSeries (σ : Bool) (i : Fin 4) : ℤ⟦X⟧ :=
  if σ then positiveSeries i else invOfUnit (positiveSeries i) 1

/-- The local weight $`w_{\sigma, i}(m) \in \mathbb{Z}` of an embedded square-zero pseudoholomorphic
torus with label $`(\sigma, i)` appearing with multiplicity {lean}`m`: the {lean}`m`-th coefficient
of {lean}`torusWeightSeries σ i`.
-/
noncomputable def torusWeight (σ : Bool) (i : Fin 4) (m : ℕ) : ℤ :=
  coeff m (torusWeightSeries σ i)

/-- The local weight $`w_{\sigma, i}(m)` is the {lean}`m`-th coefficient of the local series
$`f_{\sigma, i}`. -/
@[simp]
theorem torusWeight_def (σ : Bool) (i : Fin 4) (m : ℕ) :
    torusWeight σ i m = coeff m (torusWeightSeries σ i) := by
  rw [torusWeight]

/-- For a finite family {lean}`s` of tori, the torus $`c` carrying the label $`(\sigma c, i c)`, the
{lean}`n`-th coefficient of the product of the local series is the sum, over all ways $`l` of
distributing the total multiplicity {lean}`n` among the tori, of the products of the local weights
$`w_{\sigma c, i c}(l c)`.
-/
theorem coeff_prod_torusWeightSeries {ι : Type*} [DecidableEq ι] (s : Finset ι) (σ : ι → Bool)
    (i : ι → Fin 4) (n : ℕ) :
    coeff n (∏ c ∈ s, torusWeightSeries (σ c) (i c)) =
      ∑ l ∈ s.finsuppAntidiag n, ∏ c ∈ s, torusWeight (σ c) (i c) (l c) :=
  coeff_prod _ n s

/-- Every local series has constant term $`1`, so the multiplicity-zero weight is $`1`. -/
@[simp]
theorem constantCoeff_torusWeightSeries (σ : Bool) (i : Fin 4) :
    constantCoeff (torusWeightSeries σ i) = 1 := by
  cases σ <;> fin_cases i <;> simp [torusWeightSeries, positiveSeries, constantCoeff_invOfUnit]

/-- The multiplicity-zero weight of every torus is $`1`. -/
theorem torusWeight_zero (σ : Bool) (i : Fin 4) : torusWeight σ i 0 = 1 := by
  simp [torusWeight_def]

/-- The negative series is a right inverse of the positive series with the same index. -/
theorem torusWeightSeries_true_mul_false (i : Fin 4) :
    torusWeightSeries true i * torusWeightSeries false i = 1 := by
  simpa [torusWeightSeries] using
    mul_invOfUnit _ 1 (constantCoeff_torusWeightSeries true i)

/-- The negative series is a left inverse of the positive series with the same index. -/
theorem torusWeightSeries_false_mul_true (i : Fin 4) :
    torusWeightSeries false i * torusWeightSeries true i = 1 := by
  simpa [torusWeightSeries] using
    invOfUnit_mul _ 1 (constantCoeff_torusWeightSeries true i)

/-- Reversing the determinant sign inverts the local series. -/
theorem torusWeightSeries_not_mul (σ : Bool) (i : Fin 4) :
    torusWeightSeries (!σ) i * torusWeightSeries σ i = 1 := by
  cases σ
  · exact torusWeightSeries_true_mul_false i
  · exact torusWeightSeries_false_mul_true i

/-- Reversing the determinant sign inverts the local series. -/
theorem torusWeightSeries_mul_not (σ : Bool) (i : Fin 4) :
    torusWeightSeries σ i * torusWeightSeries (!σ) i = 1 := by
  rw [mul_comm, torusWeightSeries_not_mul]

/-- Every local series is a unit of {lean}`ℤ⟦X⟧`. -/
theorem isUnit_torusWeightSeries (σ : Bool) (i : Fin 4) : IsUnit (torusWeightSeries σ i) :=
  IsUnit.of_mul_eq_one _ (torusWeightSeries_mul_not σ i)

/-- A series equals the negative series $`f_{-, i}` exactly when it inverts $`f_{+, i}`. -/
theorem torusWeightSeries_false_eq_iff (i : Fin 4) (φ : ℤ⟦X⟧) :
    torusWeightSeries false i = φ ↔ torusWeightSeries true i * φ = 1 := by
  refine ⟨fun h ↦ h ▸ torusWeightSeries_true_mul_false i, fun h ↦ ?_⟩
  rw [← mul_one (torusWeightSeries false i), ← h, ← mul_assoc,
    torusWeightSeries_false_mul_true, one_mul]

/-! ### The rational-function identities -/

/-- $`f_{+,0}` is the geometric series $`1 + X + X^2 + \cdots`. -/
@[simp]
theorem torusWeightSeries_true_zero : torusWeightSeries true 0 = mk 1 := by
  simp [torusWeightSeries, positiveSeries]

/-- $`f_{+,1}` is the polynomial $`1 + X`. -/
@[simp]
theorem torusWeightSeries_true_one : torusWeightSeries true 1 = 1 + X := by
  simp [torusWeightSeries, positiveSeries]

/-- $`f_{+,0} = 1 / (1 - X)`. -/
theorem torusWeightSeries_true_zero_mul : torusWeightSeries true 0 * (1 - X) = 1 := by
  simpa using mk_one_mul_one_sub_eq_one ℤ

/-- $`f_{+,2} = (1 + X) / (1 + X^2)`. -/
theorem torusWeightSeries_true_two_mul :
    torusWeightSeries true 2 * (1 + X ^ 2) = 1 + X := by
  simp only [torusWeightSeries, positiveSeries, ite_true]
  rw [mul_assoc, invOfUnit_mul _ 1 (by simp), mul_one]

/-- $`f_{+,3} = (1 + X) (1 - X^2) / (1 + X^2)`. -/
theorem torusWeightSeries_true_three_mul :
    torusWeightSeries true 3 * (1 + X ^ 2) = (1 + X) * (1 - X ^ 2) := by
  simp only [torusWeightSeries, positiveSeries, ite_true]
  rw [mul_assoc, invOfUnit_mul _ 1 (by simp), mul_one]

/-- $`f_{-,0} = 1 - X`. -/
@[simp]
theorem torusWeightSeries_false_zero : torusWeightSeries false 0 = 1 - X := by
  rw [torusWeightSeries_false_eq_iff, torusWeightSeries_true_zero_mul]

/-- $`f_{-,1} = 1 / (1 + X)`. -/
theorem torusWeightSeries_false_one_mul : torusWeightSeries false 1 * (1 + X) = 1 := by
  simpa using torusWeightSeries_false_mul_true 1

/-- $`f_{-,2} = (1 + X^2) / (1 + X)`. -/
theorem torusWeightSeries_false_two_mul :
    torusWeightSeries false 2 * (1 + X) = 1 + X ^ 2 := by
  rw [← torusWeightSeries_true_two_mul, ← mul_assoc, mul_comm _ (torusWeightSeries true 2),
    torusWeightSeries_true_mul_false, one_mul]

/-- $`f_{-,3} = (1 + X^2) / ((1 + X) (1 - X^2))`. -/
theorem torusWeightSeries_false_three_mul :
    torusWeightSeries false 3 * ((1 + X) * (1 - X ^ 2)) = 1 + X ^ 2 := by
  rw [← torusWeightSeries_true_three_mul, ← mul_assoc, mul_comm _ (torusWeightSeries true 3),
    torusWeightSeries_true_mul_false, one_mul]

/-! ### Closed forms for the multiplicity weights

Each closed form is checked against the coefficient recurrence obtained by multiplying by the
denominator of the corresponding rational function, which is a unit of {lean}`ℤ⟦X⟧`. -/

/-- The multiplicity weights of $`f_{+,2} = (1 + X) / (1 + X^2)` are
$`1, 1, -1, -1, 1, 1, \ldots`. -/
@[simp]
theorem coeff_torusWeightSeries_true_two (m : ℕ) :
    coeff m (torusWeightSeries true 2) = (-1) ^ (m / 2) := by
  suffices torusWeightSeries true 2 = mk fun m ↦ (-1) ^ (m / 2) by simp [this]
  refine (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X ^ 2 : ℤ⟦X⟧)).mul_right_cancel ?_
  rw [torusWeightSeries_true_two_mul]
  ext (_ | _ | n)
  · simp
  · simp [mul_add, coeff_mul_X_pow']
  · simp only [mul_add, map_add, mul_one]
    rw [coeff_mul_X_pow']
    simp [coeff_X, Nat.add_assoc, Nat.add_div_right, pow_succ]

/-- The multiplicity weights of $`f_{+,3} = (1 + X) (1 - X^2) / (1 + X^2)` are
$`1, 1, -2, -2, 2, 2, \ldots`. -/
@[simp]
theorem coeff_torusWeightSeries_true_three (m : ℕ) :
    coeff m (torusWeightSeries true 3) = if m ≤ 1 then 1 else 2 * (-1) ^ (m / 2) := by
  suffices torusWeightSeries true 3 =
      mk fun m ↦ if m ≤ 1 then 1 else 2 * (-1) ^ (m / 2) by simp [this]
  refine (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X ^ 2 : ℤ⟦X⟧)).mul_right_cancel ?_
  rw [torusWeightSeries_true_three_mul]
  ext (_ | _ | _ | _ | n)
  · simp
  · simp [mul_add, mul_sub, coeff_mul_X_pow']
  · simp only [mul_add, map_add, mul_one]
    rw [coeff_mul_X_pow']
    simp [mul_sub, add_mul, coeff_X, pow_succ]
  · simp only [mul_add, map_add, mul_one]
    rw [coeff_mul_X_pow']
    simp [mul_sub, add_mul, coeff_X, pow_succ]
  · simp only [mul_add, map_add, mul_one]
    rw [coeff_mul_X_pow']
    have h : (n + 4) / 2 = n / 2 + 2 := by omega
    simp [mul_sub, add_mul, coeff_X, Nat.add_assoc, h, pow_succ]

/-- The multiplicity weights of $`f_{-,1} = 1 / (1 + X)` are $`1, -1, 1, -1, \ldots`. -/
@[simp]
theorem coeff_torusWeightSeries_false_one (m : ℕ) :
    coeff m (torusWeightSeries false 1) = (-1) ^ m := by
  suffices torusWeightSeries false 1 = mk fun m ↦ (-1) ^ m by simp [this]
  rw [torusWeightSeries_false_eq_iff, torusWeightSeries_true_one, mul_comm]
  exact mk_neg_one_pow_mul_one_add_eq_one ℤ

/-- The multiplicity weights of $`f_{-,2} = (1 + X^2) / (1 + X)` are
$`1, -1, 2, -2, 2, -2, \ldots`. -/
@[simp]
theorem coeff_torusWeightSeries_false_two (m : ℕ) :
    coeff m (torusWeightSeries false 2) = if m ≤ 1 then (-1) ^ m else 2 * (-1) ^ m := by
  suffices torusWeightSeries false 2 =
      mk fun m ↦ if m ≤ 1 then (-1) ^ m else 2 * (-1) ^ m by simp [this]
  refine (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X : ℤ⟦X⟧)).mul_right_cancel ?_
  rw [torusWeightSeries_false_two_mul]
  ext (_ | _ | n)
  · simp
  · simp [mul_add]
  · simp only [mul_add, map_add, mul_one]
    rw [coeff_succ_mul_X]
    rcases n with _ | n <;> simp [coeff_X, pow_succ]

/-- The multiplicity weights of $`f_{-,3} = (1 + X^2) / ((1 + X) (1 - X^2))` are
$`1, -1, 3, -3, 5, -5, \ldots`. -/
@[simp]
theorem coeff_torusWeightSeries_false_three (m : ℕ) :
    coeff m (torusWeightSeries false 3) = (-1) ^ m * (2 * ((m / 2 : ℕ) : ℤ) + 1) := by
  suffices torusWeightSeries false 3 = mk fun m ↦ (-1) ^ m * (2 * ((m / 2 : ℕ) : ℤ) + 1) by
    simp [this]
  refine (isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit ((1 + X) * (1 - X ^ 2) : ℤ⟦X⟧)).mul_right_cancel ?_
  rw [torusWeightSeries_false_three_mul]
  ext (_ | _ | _ | n)
  · simp
  · simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow']
  · rw [← mul_assoc]
    simp only [mul_sub, map_sub, mul_one, coeff_mul_X_pow', mul_add, map_add,
      coeff_succ_mul_X]
    simp [coeff_X_pow]
  · rw [← mul_assoc]
    simp only [mul_sub, map_sub, mul_one, coeff_mul_X_pow', mul_add, map_add,
      coeff_succ_mul_X]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    all_goals
      simp [pow_succ, pow_mul, coeff_X]
      omega

/-- A torus taken once has weight $`w_{\sigma, i}(1) = 1` if its determinant sign {lean}`σ` is
positive and $`-1` if it is negative, whatever its index {lean}`i`. -/
@[simp]
theorem coeff_one_torusWeightSeries (σ : Bool) (i : Fin 4) :
    coeff 1 (torusWeightSeries σ i) = if σ then 1 else -1 := by
  fin_cases i <;> cases σ <;> simp [coeff_X]

/-! ### Bifurcation identities

Along a generic path of almost complex structures the set of embedded square-zero tori changes
through bifurcations, and the local series are such that the weighted count does not change.

* *Birth and death.* Two tori of the same class and index with opposite determinant signs appear or
  disappear together. Their contributions cancel since $`f_{\sigma, i} f_{\lnot\sigma, i} = 1`
  ({forward}`TauCeti.torusWeightSeries_mul_not`).
* *Period doubling.* The operator of a torus {name}`C` twisted by one nontrivial sign character
  $`\iota` acquires a kernel, so the sign of that twisted operator changes and the index of
  {name}`C` moves between $`i` and $`i + 1`, the sign of $`\iota` being positive at index $`i`. A
  torus close to the double cover of {name}`C` determined by $`\iota`, in twice the class of
  {name}`C`, appears or disappears with it. The new torus is assigned the index
  {forward_lean}`i % 2`: of the nontrivial sign characters of the double cover, the one pulled back
  from {name}`C` is the common restriction of the two characters of {name}`C` other than $`\iota`,
  whose signs contain $`i` negative ones, while the other two come from characters of {name}`C` of
  order four. The identities

  $`f_{\sigma, i}(t) = f_{\sigma, i + 1}(t) f_{\sigma, i \% 2}(t^2)`,
  $`f_{\sigma, i + 1}(t) = f_{\sigma, i}(t) f_{\lnot\sigma, i \% 2}(t^2)`

  ({forward}`TauCeti.torusWeightSeries_castSucc`, {forward}`TauCeti.torusWeightSeries_succ`) show
  that a torus of label $`(\sigma, i)` contributes as much as a torus of label $`(\sigma, i + 1)`
  together with one of label {forward_lean}`(σ, i % 2)` in twice its class, and that a torus of
  label $`(\sigma, i + 1)` contributes as much as a torus of label $`(\sigma, i)` together with one
  of label {forward_lean}`(!σ, i % 2)` in twice its class.

These are identities of the local series, valid for every multiplicity and both determinant
signs. The bifurcation analysis producing the label changes is separate. The ray versions are
{forward}`TauCeti.rayTorusWeightSeries_insert_insert`,
{forward}`TauCeti.rayTorusWeightSeries_insert_eq_update_castSucc` and
{forward}`TauCeti.rayTorusWeightSeries_insert_eq_update_succ`. -/

/-- $`1 / (1 - t) = (1 + t) / (1 - t^2)`. -/
private theorem torusWeightSeries_true_zero_eq :
    torusWeightSeries true 0 =
      torusWeightSeries true 1 * expand 2 two_ne_zero (torusWeightSeries true 0) := by
  refine (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 - X : ℤ⟦X⟧)).mul_right_cancel ?_
  rw [torusWeightSeries_true_zero_mul, torusWeightSeries_true_one, torusWeightSeries_true_zero]
  linear_combination -expand_mk_one_mul_one_sub_X_pow (R := ℤ) 2 two_ne_zero

/-- $`1 + t = (1 + t) / (1 + t^2) \cdot (1 + t^2)`. -/
private theorem torusWeightSeries_true_one_eq :
    torusWeightSeries true 1 =
      torusWeightSeries true 2 * expand 2 two_ne_zero (torusWeightSeries true 1) := by
  simp [torusWeightSeries_true_two_mul]

/-- $`(1 + t) / (1 + t^2) = (1 + t) (1 - t^2) / (1 + t^2) \cdot 1 / (1 - t^2)`. -/
private theorem torusWeightSeries_true_two_eq :
    torusWeightSeries true 2 =
      torusWeightSeries true 3 * expand 2 two_ne_zero (torusWeightSeries true 0) := by
  refine (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X ^ 2 : ℤ⟦X⟧)).mul_right_cancel ?_
  rw [torusWeightSeries_true_two_mul, torusWeightSeries_true_zero]
  linear_combination -(1 + X) * expand_mk_one_mul_one_sub_X_pow (R := ℤ) 2 two_ne_zero -
    expand 2 two_ne_zero (mk 1) * torusWeightSeries_true_three_mul

/-- *Period-doubling identity* of the local series: for $`j \in \{0, 1, 2\}`,
$`f_{\sigma, j}(t) = f_{\sigma, j + 1}(t) f_{\sigma, j \% 2}(t^2)`, the indices {lean}`j`, $`j + 1`
and {lean}`j % 2` being {lean}`j.castSucc`, {lean}`j.succ` and {lean}`(j % 2).castSucc` in
{lean}`Fin 4`. A torus of label $`(\sigma, j)` contributes as much as a torus of label
$`(\sigma, j + 1)` together with a torus of label {lean}`(σ, j % 2)` in twice its class. -/
theorem torusWeightSeries_castSucc (σ : Bool) (j : Fin 3) :
    torusWeightSeries σ j.castSucc =
      torusWeightSeries σ j.succ * expand 2 two_ne_zero (torusWeightSeries σ (j % 2).castSucc) := by
  have htrue : torusWeightSeries true j.castSucc = torusWeightSeries true j.succ *
      expand 2 two_ne_zero (torusWeightSeries true (j % 2).castSucc) := by
    -- The indices `j.castSucc`, `j.succ` and `(j % 2).castSucc` are numerals for each `j`.
    fin_cases j
    exacts [torusWeightSeries_true_zero_eq, torusWeightSeries_true_one_eq,
      torusWeightSeries_true_two_eq]
  cases σ
  · rw [torusWeightSeries_false_eq_iff, htrue]
    calc _ = torusWeightSeries true j.succ * torusWeightSeries false j.succ *
          expand 2 two_ne_zero (torusWeightSeries true (j % 2).castSucc *
            torusWeightSeries false (j % 2).castSucc) := by
          rw [map_mul]; ring
      _ = 1 := by simp [torusWeightSeries_true_mul_false]
  · exact htrue

/-- *Period-doubling identity*, read in the other direction: for $`j \in \{0, 1, 2\}`,
$`f_{\sigma, j + 1}(t) = f_{\sigma, j}(t) f_{\lnot\sigma, j \% 2}(t^2)`, the indices $`j + 1`,
{lean}`j` and {lean}`j % 2` being {lean}`j.succ`, {lean}`j.castSucc` and {lean}`(j % 2).castSucc` in
{lean}`Fin 4`. A torus of label $`(\sigma, j + 1)` contributes as much as a torus of label
$`(\sigma, j)` together with a torus of the opposite determinant sign and index {lean}`j % 2` in
twice its class. -/
theorem torusWeightSeries_succ (σ : Bool) (j : Fin 3) :
    torusWeightSeries σ j.succ =
      torusWeightSeries σ j.castSucc *
        expand 2 two_ne_zero (torusWeightSeries (!σ) (j % 2).castSucc) := by
  rw [torusWeightSeries_castSucc σ j, mul_assoc, ← map_mul, torusWeightSeries_mul_not, map_one,
    mul_one]

/-! ### Tori on a square-zero homology ray

Let $`A_0` be a primitive square-zero class. A torus whose class is $`m \cdot A_0` and which appears
with multiplicity $`l` contributes the class $`(m \cdot l) \cdot A_0`, so its local series enters
the count of configurations on the ray of $`A_0` with $`t` replaced by $`t^m`. The coefficient
expansion, the finite cutoff and the infinite product specialise the corresponding results of
{module}`TauCeti.RingTheory.PowerSeries.Expand` for products of expanded power series. -/

section Ray

variable {ι : Type*}

/-- The weight series $`\prod_{c \in s} f_{\sigma(c), i(c)}(t^{m(c)})` of a finite family {lean}`s`
of embedded square-zero pseudoholomorphic tori on the homology ray of a primitive class $`A_0`, the
torus $`c` having class $`m c \cdot A_0` and label $`(\sigma c, i c)`. Its $`n`-th coefficient is
the sum, over the multiplicity assignments of total class $`n \cdot A_0`, of the products of the
local weights ({forward}`TauCeti.coeff_rayTorusWeightSeries`). -/
noncomputable def rayTorusWeightSeries (s : Finset ι) (m : ι → ℕ+) (σ : ι → Bool)
    (i : ι → Fin 4) : ℤ⟦X⟧ :=
  ∏ c ∈ s, expand (m c) (m c).ne_zero (torusWeightSeries (σ c) (i c))

/-- The ray series is the product of the local series evaluated at $`t^m c`. -/
theorem rayTorusWeightSeries_def (s : Finset ι) (m : ι → ℕ+) (σ : ι → Bool) (i : ι → Fin 4) :
    rayTorusWeightSeries s m σ i =
      ∏ c ∈ s, expand (m c) (m c).ne_zero (torusWeightSeries (σ c) (i c)) := by
  rw [rayTorusWeightSeries]

/-- The ray series has constant term $`1`. -/
@[simp]
theorem constantCoeff_rayTorusWeightSeries (s : Finset ι) (m : ι → ℕ+) (σ : ι → Bool)
    (i : ι → Fin 4) : constantCoeff (rayTorusWeightSeries s m σ i) = 1 := by
  simp [rayTorusWeightSeries_def, map_prod, constantCoeff_expand]

/-- *Independent-component expansion* of the ray series: its {lean}`n`-th coefficient is the sum,
over all configurations $`l` of total class $`n \cdot A_0` (the elements of
{lean}`s.weightedFinsuppAntidiag m n`), of the products of the local weights
$`w_{\sigma c, i c}(l c)`. -/
theorem coeff_rayTorusWeightSeries (s : Finset ι) (m : ι → ℕ+) (σ : ι → Bool) (i : ι → Fin 4)
    (n : ℕ) :
    coeff n (rayTorusWeightSeries s m σ i) =
      ∑ l ∈ s.weightedFinsuppAntidiag m n, ∏ c ∈ s, torusWeight (σ c) (i c) (l c) :=
  coeff_prod_expand s m _ n

/-- *Finite cutoff* for the ray series: adjoining tori whose classes are all larger than
$`n \cdot A_0` does not change the {lean}`n`-th coefficient. -/
theorem coeff_rayTorusWeightSeries_of_subset {s t : Finset ι} (hst : s ⊆ t) {m : ι → ℕ+}
    (σ : ι → Bool) (i : ι → Fin 4) {n : ℕ} (h : ∀ c ∈ t, c ∉ s → n < m c) :
    coeff n (rayTorusWeightSeries t m σ i) = coeff n (rayTorusWeightSeries s m σ i) :=
  coeff_prod_expand_of_subset hst h fun c _ _ ↦ constantCoeff_torusWeightSeries (σ c) (i c)

/-- Adjoining a torus $`c \notin s` multiplies the ray series by its factor
$`f_{\sigma c, i c}(t^m c)`. -/
@[simp]
theorem rayTorusWeightSeries_insert [DecidableEq ι] {s : Finset ι} {c : ι} (hc : c ∉ s)
    (m : ι → ℕ+) (σ : ι → Bool) (i : ι → Fin 4) :
    rayTorusWeightSeries (insert c s) m σ i =
      expand (m c) (m c).ne_zero (torusWeightSeries (σ c) (i c)) *
        rayTorusWeightSeries s m σ i := by
  simp only [rayTorusWeightSeries_def, Finset.prod_insert hc]

/-- *Birth and death* on the ray: adjoining two tori {lean}`c` and {lean}`d` of the same class, with
the same index and opposite determinant signs, does not change the ray series. -/
theorem rayTorusWeightSeries_insert_insert [DecidableEq ι] {s : Finset ι} {c d : ι} (hc : c ∉ s)
    (hd : d ∉ s) {m : ι → ℕ+} (hm : m d = m c) {σ : ι → Bool} (hσ : σ d = !σ c)
    {i : ι → Fin 4} (hi : i d = i c) :
    rayTorusWeightSeries (insert c (insert d s)) m σ i = rayTorusWeightSeries s m σ i := by
  have hcd : c ≠ d := ne_of_apply_ne σ (by simp [hσ])
  rw [rayTorusWeightSeries_insert (by simp [hcd, hc]), rayTorusWeightSeries_insert hd, ← mul_assoc,
    hm, hσ, hi, ← map_mul, torusWeightSeries_mul_not, map_one, one_mul]

/-- Adjoining a torus {lean}`d` of twice the class of $`c \in s` changes the ray series as
relabelling {lean}`c` with index {lean}`k`, provided
$`f_{\sigma c, i c}(t) f_{\sigma d, i d}(t^2) = f_{\sigma c, k}(t)`. -/
private theorem rayTorusWeightSeries_insert_eq_update [DecidableEq ι] {s : Finset ι} {c d : ι}
    (hc : c ∈ s) (hd : d ∉ s) {m : ι → ℕ+} (hm : m d = 2 * m c) {σ : ι → Bool}
    {i : ι → Fin 4} {k : Fin 4}
    (h : torusWeightSeries (σ c) (i c) * expand 2 two_ne_zero (torusWeightSeries (σ d) (i d)) =
      torusWeightSeries (σ c) k) :
    rayTorusWeightSeries (insert d s) m σ i =
      rayTorusWeightSeries s m σ (Function.update i c k) := by
  have hexp : expand (m d) (m d).ne_zero (torusWeightSeries (σ d) (i d)) =
      expand (m c) (m c).ne_zero (expand 2 two_ne_zero (torusWeightSeries (σ d) (i d))) := by
    rw [← expand_mul]
    simp [hm, mul_comm]
  have herase : ∏ x ∈ s.erase c, expand (m x) (m x).ne_zero
      (torusWeightSeries (σ x) (Function.update i c k x)) =
      ∏ x ∈ s.erase c, expand (m x) (m x).ne_zero (torusWeightSeries (σ x) (i x)) :=
    Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [rayTorusWeightSeries_insert hd, rayTorusWeightSeries_def, rayTorusWeightSeries_def,
    ← Finset.mul_prod_erase s _ hc, ← Finset.mul_prod_erase s _ hc, herase, Function.update_self,
    ← h, map_mul, hexp]
  ring

/-- *Period doubling* on the ray: let $`c \in s` have index $`j + 1` ({lean}`i c = j.succ`), and
adjoin a torus $`d \notin s` of twice the class of {lean}`c`, with the determinant sign of {lean}`c`
and index {lean}`j % 2` ({lean}`i d = (j % 2).castSucc`). The ray series is that of {lean}`s` with
{lean}`c` relabelled with index {lean}`j` ({lean}`j.castSucc`). -/
theorem rayTorusWeightSeries_insert_eq_update_castSucc [DecidableEq ι] {s : Finset ι}
    {c d : ι} (hc : c ∈ s) (hd : d ∉ s) {m : ι → ℕ+} (hm : m d = 2 * m c) {σ : ι → Bool}
    (hσ : σ d = σ c) {i : ι → Fin 4} {j : Fin 3} (hic : i c = j.succ)
    (hid : i d = (j % 2).castSucc) :
    rayTorusWeightSeries (insert d s) m σ i =
      rayTorusWeightSeries s m σ (Function.update i c j.castSucc) :=
  rayTorusWeightSeries_insert_eq_update hc hd hm <| by
    rw [hσ, hic, hid, ← torusWeightSeries_castSucc]

/-- *Period doubling* on the ray, in the other direction: let $`c \in s` have index {lean}`j`
({lean}`i c = j.castSucc`), and adjoin a torus $`d \notin s` of twice the class of {lean}`c`, with
the opposite determinant sign and index {lean}`j % 2` ({lean}`i d = (j % 2).castSucc`). The ray
series is that of {lean}`s` with {lean}`c` relabelled with index $`j + 1` ({lean}`j.succ`). -/
theorem rayTorusWeightSeries_insert_eq_update_succ [DecidableEq ι] {s : Finset ι} {c d : ι}
    (hc : c ∈ s) (hd : d ∉ s) {m : ι → ℕ+} (hm : m d = 2 * m c) {σ : ι → Bool}
    (hσ : σ d = !σ c) {i : ι → Fin 4} {j : Fin 3} (hic : i c = j.castSucc)
    (hid : i d = (j % 2).castSucc) :
    rayTorusWeightSeries (insert d s) m σ i =
      rayTorusWeightSeries s m σ (Function.update i c j.succ) :=
  rayTorusWeightSeries_insert_eq_update hc hd hm <| by
    rw [hσ, hic, hid, torusWeightSeries_succ (σ c) j]

open scoped PowerSeries.WithPiTopology

/-- The ray factors $`f_{\sigma c, i c}(t^m c)` of a family of tori with finitely many tori in each
class $`m \cdot A_0` have an infinite product in the coefficientwise topology
({name}`PowerSeries.WithPiTopology.instTopologicalSpace`) on {lean}`ℤ⟦X⟧`. -/
theorem multipliable_expand_torusWeightSeries {m : ι → ℕ+}
    (hm : ∀ n : ℕ, {c | (m c : ℕ) ≤ n}.Finite) (σ : ι → Bool) (i : ι → Fin 4) :
    Multipliable fun c ↦ expand (m c) (m c).ne_zero (torusWeightSeries (σ c) (i c)) :=
  multipliable_expand hm fun c ↦ constantCoeff_torusWeightSeries (σ c) (i c)

/-- The {lean}`n`-th coefficient of the infinite ray product $`\prod_c f_{\sigma c, i c}(t^m c)`,
over a family of tori with finitely many tori in each class, is that of the ray series of any finite
subfamily containing every torus of class at most $`n \cdot A_0`. -/
theorem coeff_tprod_expand_torusWeightSeries {m : ι → ℕ+}
    (hm : ∀ n : ℕ, {c | (m c : ℕ) ≤ n}.Finite) (σ : ι → Bool) (i : ι → Fin 4) {s : Finset ι}
    {n : ℕ} (hs : ∀ c, (m c : ℕ) ≤ n → c ∈ s) :
    coeff n (∏' c, expand (m c) (m c).ne_zero (torusWeightSeries (σ c) (i c))) =
      coeff n (rayTorusWeightSeries s m σ i) :=
  coeff_tprod_expand hm (fun c ↦ constantCoeff_torusWeightSeries (σ c) (i c)) hs

end Ray

end TauCeti
