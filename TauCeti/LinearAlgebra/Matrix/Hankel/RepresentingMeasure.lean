/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.LinearAlgebra.Matrix.Hankel.PosSemidef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Moments.CompactDeterminacy
import scripts.DocRoles

set_option doc.verso true

/-!
# Representing measures, rank, and singular moment sections

A measure $`\mu` on $`\mathbb{R}` _represents_ a sequence $`m : \mathbb{N} \to \mathbb{R}` up to
degree $`d` when every power $`x \mapsto x^k` with $`k \le d` is $`\mu`-integrable with
$`\int x^k \, d\mu = m(k)` ({forward}`TauCeti.RepresentsUpTo`); it represents $`m` when this holds
in every degree ({forward}`TauCeti.Represents`). The integrability clause matters, since the Bochner
integral of a non-integrable function is $`0`: without it the Cauchy measure
$`dx / (\pi (1 + x^2))`, whose support is all of $`\mathbb{R}`, would represent $`1, 0, 0` up to
degree $`2`.

If $`\mu` represents $`m` up to degree $`2 n`, the Riesz functional of $`m` is integration against
$`\mu` on the polynomials of degree at most $`2 n`, so the Hankel form of the section of size
$`n + 1` is
$`\xi \cdot (\operatorname{hankelMatrix}(m, n + 1)\, \eta) = \int p_{\xi} p_{\eta} \, d\mu` for
$`p_{\xi} = \sum_{i \le n} \xi_i X^i`. In particular the section is positive semidefinite, and a
vector $`\xi` lies in its kernel exactly when $`p_{\xi}` vanishes on the support of $`\mu`, because
$`\int p_{\xi}^2 \, d\mu = 0` forces the continuous function $`p_{\xi}` to vanish on the support.
The kernel of the section is thus the kernel of the rectangular Vandermonde matrix of the support,
and the rank of the section is $`\min(n + 1, |\operatorname{supp} \mu|)`. For a measure with
infinite support every section has full rank, and for a measure with $`s` atoms the sections of size
at least $`s` have rank $`s`.

If the section of size $`k + 1` is singular, any two measures representing $`m` up to degree
$`2 \cdot k` are carried by the roots of a common nonzero polynomial of degree at most $`k`.
The finite-support moment determinacy theorem
{name}`TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support` then gives uniqueness.

## Main definitions

* {forward_lean}`TauCeti.RepresentsUpTo μ m d`: $`\mu` represents $`m` up to degree $`d`.
* {forward_lean}`TauCeti.Represents μ m`: $`\mu` represents $`m` in every degree.

## Main results

* {forward}`TauCeti.RepresentsUpTo.integral_eval`: integration against a representing measure is the
  Riesz functional on the polynomials of degree at most $`d`.
* {forward}`TauCeti.RepresentsUpTo.dotProduct_hankelMatrix_mulVec`: the Hankel form of the section
  of size $`n + 1` as an integral.
* {forward}`TauCeti.RepresentsUpTo.posSemidef_hankelMatrix`,
  {forward}`TauCeti.Represents.posSemidef_hankel`: the Hankel sections, and the infinite Hankel
  matrix, of a represented sequence are positive semidefinite.
* {forward}`TauCeti.RepresentsUpTo.hankelMatrix_mulVec_eq_zero_iff`: the kernel of the section
  consists of the coefficient vectors of the polynomials vanishing on the support.
* {forward}`TauCeti.RepresentsUpTo.rank_hankelMatrix_eq_min`: the rank of the section of size
  $`n + 1` is $`\min(n + 1, |\operatorname{supp} \mu|)`.
* {forward}`TauCeti.rank_hankelMatrix_sum_mul_pow`: the section of size $`N` of the moment sequence
  of $`\sum_{x \in s} w x \delta_x`, with weights positive on $`s`, has rank $`\min(N, |s|)`.
* {forward}`TauCeti.represents_dirac`, {forward}`TauCeti.represents_zero`,
  {forward}`TauCeti.RepresentsUpTo.add`, {forward}`TauCeti.RepresentsUpTo.smul`,
  {forward}`TauCeti.RepresentsUpTo.sum`: Dirac masses represent the sequences of powers, and
  representing measures add, scale and sum.
* {forward}`TauCeti.represents_sum_smul_dirac`: the atomic measure $`\sum_{x \in s} w x \delta_x`
  represents $`k \mapsto \sum_{x \in s} w(x) x^k`.
* {forward}`TauCeti.represents_map_subtypeVal`: the image in $`\mathbb{R}` of a finite measure on a
  bounded set represents its moment sequence.
* {forward}`TauCeti.represents_of_isCompact_support`: a finite measure with compact support
  represents its moment sequence.
* {forward}`TauCeti.eq_of_representsUpTo_of_not_posDef`: uniqueness of the representing measure for
  a singular moment section.

## References

* K. Schmüdgen, _Ten Lectures on the Moment Problem_, arXiv:2008.12698, Proposition 9.2,
  p. 68, and Proposition 9.10, pp. 71–72 (the rank of a moment section of a finitely atomic
  measure).
* A. Zalar, _The strong truncated Hamburger moment problem with and without gaps_,
  arXiv:2101.00486, Theorem 2.4 (i) (uniqueness in the singular case).
-/

public section

open MeasureTheory Polynomial Matrix
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} {m m' : ℕ → ℝ} {d n : ℕ}

section Defs

/-- The measure {lean}`μ` _represents the sequence {lean}`m` up to degree {lean}`d`_: for every
$`k \le d` the power $`x \mapsto x^k` is {lean}`μ`-integrable and $`\int x^k \, d\mu = m(k)`. -/
def RepresentsUpTo (μ : Measure ℝ) (m : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ k ≤ d, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k

/-- The measure {lean}`μ` _represents the sequence {lean}`m`_: every power $`x \mapsto x^k` is
{lean}`μ`-integrable and $`\int x^k \, d\mu = m(k)`, that is, {lean}`m` is the moment sequence of
{lean}`μ`.
-/
def Represents (μ : Measure ℝ) (m : ℕ → ℝ) : Prop :=
  ∀ k, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k

/-- The defining property of {name}`TauCeti.RepresentsUpTo`. -/
theorem representsUpTo_iff :
    RepresentsUpTo μ m d ↔ ∀ k ≤ d, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k :=
  Iff.rfl

/-- The defining property of {name}`TauCeti.Represents`. -/
theorem represents_iff :
    Represents μ m ↔ ∀ k, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k :=
  Iff.rfl

/-- A measure represents {lean}`m` exactly when it represents {lean}`m` up to every degree. -/
theorem represents_iff_forall_representsUpTo : Represents μ m ↔ ∀ d, RepresentsUpTo μ m d :=
  ⟨fun h _ k _ => h k, fun h k => h k k le_rfl⟩

/-- A measure representing {lean}`m` represents it up to every degree. -/
theorem Represents.representsUpTo (h : Represents μ m) (d : ℕ) : RepresentsUpTo μ m d :=
  represents_iff_forall_representsUpTo.mp h d

/-- Representing {lean}`m` up to degree {lean}`d` implies representing it up to every lower degree.
-/
theorem RepresentsUpTo.mono (h : RepresentsUpTo μ m d) {d' : ℕ} (hd : d' ≤ d) :
    RepresentsUpTo μ m d' :=
  fun k hk => h k (hk.trans hd)

/-- The powers of degree at most {lean}`d` are integrable against a measure representing a sequence
up to degree {lean}`d`. -/
theorem RepresentsUpTo.integrable_pow (h : RepresentsUpTo μ m d) {k : ℕ} (hk : k ≤ d) :
    Integrable (fun x : ℝ => x ^ k) μ :=
  (h k hk).1

/-- A measure representing {lean}`m` up to degree {lean}`d` is finite. -/
theorem RepresentsUpTo.isFiniteMeasure (h : RepresentsUpTo μ m d) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).mp (by
    simpa only [pow_zero] using h.integrable_pow (Nat.zero_le _))

/-- The integral of $`x^k`, $`k \le d`, against a measure representing {lean}`m` up to degree
{lean}`d` is {lean}`m k`. -/
theorem RepresentsUpTo.integral_pow (h : RepresentsUpTo μ m d) {k : ℕ} (hk : k ≤ d) :
    ∫ x, x ^ k ∂μ = m k :=
  (h k hk).2

/-- Every power is integrable against a measure representing a sequence. -/
theorem Represents.integrable_pow (h : Represents μ m) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) μ :=
  (h k).1

/-- The integral of $`x^k` against a measure representing {lean}`m` is {lean}`m k`. -/
theorem Represents.integral_pow (h : Represents μ m) (k : ℕ) : ∫ x, x ^ k ∂μ = m k :=
  (h k).2

end Defs

section Constructions

/-- The Dirac mass at {lean}`a` represents the sequence of powers of {lean}`a`. -/
theorem represents_dirac (a : ℝ) : Represents (Measure.dirac a) (fun k => a ^ k) :=
  fun _ => ⟨integrable_dirac eNorm_lt_top, integral_dirac _ a⟩

/-- The zero measure represents the zero sequence up to every degree. -/
theorem representsUpTo_zero (d : ℕ) : RepresentsUpTo 0 0 d :=
  fun _ _ => ⟨integrable_zero_measure, by rw [integral_zero_measure, Pi.zero_apply]⟩

/-- The zero measure represents the zero sequence. -/
theorem represents_zero : Represents 0 0 :=
  represents_iff_forall_representsUpTo.mpr representsUpTo_zero

/-- The sum of two measures represents the sum of the sequences they represent. -/
theorem RepresentsUpTo.add (hμ : RepresentsUpTo μ m d) (hν : RepresentsUpTo ν m' d) :
    RepresentsUpTo (μ + ν) (m + m') d := fun _ hk =>
  ⟨(hμ.integrable_pow hk).add_measure (hν.integrable_pow hk), by
    rw [integral_add_measure (hμ.integrable_pow hk) (hν.integrable_pow hk), hμ.integral_pow hk,
      hν.integral_pow hk, Pi.add_apply]⟩

/-- The sum of two measures represents the sum of the sequences they represent. -/
theorem Represents.add (hμ : Represents μ m) (hν : Represents ν m') :
    Represents (μ + ν) (m + m') :=
  represents_iff_forall_representsUpTo.mpr fun d =>
    (hμ.representsUpTo d).add (hν.representsUpTo d)

/-- A finite multiple $`c \cdot \mu` of a measure represents {lean}`c.toReal • m` when {lean}`μ`
represents {lean}`m`. -/
theorem RepresentsUpTo.smul (h : RepresentsUpTo μ m d) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    RepresentsUpTo (c • μ) (c.toReal • m) d := fun _ hk =>
  ⟨(h.integrable_pow hk).smul_measure hc, by
    rw [integral_smul_measure, h.integral_pow hk, Pi.smul_apply]⟩

/-- A finite multiple $`c \cdot \mu` of a measure represents {lean}`c.toReal • m` when {lean}`μ`
represents {lean}`m`. -/
theorem Represents.smul (h : Represents μ m) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Represents (c • μ) (c.toReal • m) :=
  represents_iff_forall_representsUpTo.mpr fun d => (h.representsUpTo d).smul hc

/-- A finite sum of measures represents the sum of the sequences they represent. -/
theorem RepresentsUpTo.sum {ι : Type*} {s : Finset ι} {μ : ι → Measure ℝ} {m : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, RepresentsUpTo (μ i) (m i) d) :
    RepresentsUpTo (∑ i ∈ s, μ i) (∑ i ∈ s, m i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using representsUpTo_zero d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite sum of measures represents the sum of the sequences they represent. -/
theorem Represents.sum {ι : Type*} {s : Finset ι} {μ : ι → Measure ℝ} {m : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Represents (μ i) (m i)) : Represents (∑ i ∈ s, μ i) (∑ i ∈ s, m i) :=
  represents_iff_forall_representsUpTo.mpr fun d =>
    RepresentsUpTo.sum fun i hi => (h i hi).representsUpTo d

/-- The atomic measure $`\sum_{x \in s} w x \delta_x` with nonnegative weights represents the
sequence $`k \mapsto \sum_{x \in s} w(x) x^k`. -/
theorem represents_sum_smul_dirac (s : Finset ℝ) {w : ℝ → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) :
    Represents (∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x)
      fun k => ∑ x ∈ s, w x * x ^ k := by
  convert Represents.sum (s := s) (m := fun x k => (ENNReal.ofReal (w x)).toReal * x ^ k)
    fun x _ => (represents_dirac x).smul ENNReal.ofReal_ne_top using 1
  ext k
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun x hx => by rw [ENNReal.toReal_ofReal (hw x hx)]

/-- The image in $`\mathbb{R}` of a finite measure {lean}`ρ` on a bounded set {lean}`s` represents
its moment sequence $`k \mapsto \int y^k \, d\rho`. -/
theorem represents_map_subtypeVal {s : Set ℝ} (hs : Bornology.IsBounded s) (ρ : Measure s)
    [IsFiniteMeasure ρ] : Represents (ρ.map Subtype.val) fun k => ∫ y, (y : ℝ) ^ k ∂ρ := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  have hae : ∀ᵐ x ∂ρ.map Subtype.val, |x| ≤ C :=
    (ae_map_iff measurable_subtypeVal.aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr
      (ae_of_all _ fun y => (Real.norm_eq_abs _).symm.trans_le (hC y y.property))
  exact fun k => ⟨integrable_pow_of_ae_abs_le hae k, integral_map
    measurable_subtypeVal.aemeasurable (continuous_pow k).aestronglyMeasurable⟩

/-- A finite measure with compact support represents its moment sequence
{lean}`fun k => ∫ x, x ^ k ∂μ`. -/
theorem represents_of_isCompact_support [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    Represents μ fun k => ∫ x, x ^ k ∂μ := by
  obtain ⟨C, hC⟩ := hμ.isBounded.exists_norm_le
  have hae : ∀ᵐ x ∂μ, |x| ≤ C := by
    filter_upwards [Measure.support_mem_ae] with x hx
    exact (Real.norm_eq_abs x).symm.trans_le (hC x hx)
  exact fun k => ⟨integrable_pow_of_ae_abs_le hae k, rfl⟩

end Constructions

section Riesz

/-- Polynomials of degree at most {lean}`d` are integrable against a measure representing a sequence
up to degree {lean}`d`. -/
theorem RepresentsUpTo.integrable_eval (h : RepresentsUpTo μ m d) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) : Integrable (fun x => p.eval x) μ := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact integrable_finsetSum _ fun i hi =>
    (h.integrable_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul _

/-- Integration against a measure representing {lean}`m` up to degree {lean}`d` is the Riesz
functional of {lean}`m` on the polynomials of degree at most {lean}`d`. -/
theorem RepresentsUpTo.integral_eval (h : RepresentsUpTo μ m d) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) : ∫ x, p.eval x ∂μ = rieszFunctional m p := by
  have hk {i : ℕ} (hi : i ∈ Finset.range (d + 1)) : i ≤ d :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [integral_finsetSum _ fun i hi => (h.integrable_pow (hk hi)).const_mul _,
    rieszFunctional_apply,
    sum_over_range' _ (f := fun k a => a * m k) (fun _ => zero_mul _) _ (Nat.lt_succ_of_le hp)]
  exact Finset.sum_congr rfl fun i hi => by rw [integral_const_mul, h.integral_pow (hk hi)]

/-- If {lean}`μ` represents {lean}`m` up to degree $`2 n`, the Hankel form of the section of size
$`n + 1` is
$`\xi \cdot (\operatorname{hankelMatrix}(m, n + 1)\, \eta) = \int p_{\xi} p_{\eta} \, d\mu` for the
polynomials $`p_{\xi} = \sum_{i \le n} \xi_i X^i` and $`p_{\eta}`. -/
theorem RepresentsUpTo.dotProduct_hankelMatrix_mulVec (h : RepresentsUpTo μ m (2 * n))
    (ξ η : Fin (n + 1) → ℝ) :
    ξ ⬝ᵥ (hankelMatrix m (n + 1) *ᵥ η) =
      ∫ x, (∑ i, ξ i * x ^ (i : ℕ)) * ∑ j, η j * x ^ (j : ℕ) ∂μ := by
  rw [TauCeti.dotProduct_hankelMatrix_mulVec, ← h.integral_eval]
  · simp [eval_finsetSum]
  · exact natDegree_mul_le.trans (by
      linarith [natDegree_sum_fin_monomial_le ξ, natDegree_sum_fin_monomial_le η])

/-- If {lean}`μ` represents {lean}`m` up to degree $`2 n`, the Hankel section of size $`n + 1` is
positive semidefinite. -/
theorem RepresentsUpTo.posSemidef_hankelMatrix (h : RepresentsUpTo μ m (2 * n)) :
    (hankelMatrix m (n + 1)).PosSemidef := by
  refine (posSemidef_hankelMatrix_iff m (n + 1)).mpr fun p hp => ?_
  have hpn : p.natDegree ≤ n := natDegree_le_of_degree_le (Order.le_of_lt_succ hp)
  rw [← h.integral_eval (natDegree_mul_le.trans (by omega))]
  exact integral_nonneg fun x => by rw [eval_mul]; exact mul_self_nonneg _

/-- The infinite Hankel matrix $`(m (i + j))_{i,j \in \mathbb{N}}` of the moment sequence of a
measure is positive semidefinite. -/
theorem Represents.posSemidef_hankel (h : Represents μ m) :
    (Matrix.of fun i j : ℕ => m (i + j)).PosSemidef :=
  (posSemidef_hankel_iff m).mpr fun p => by
    rw [← (h.representsUpTo _).integral_eval le_rfl]
    exact integral_nonneg fun x => by rw [eval_mul]; exact mul_self_nonneg _

end Riesz

section Rank

/-- *The kernel of a moment section.* If {lean}`μ` represents {lean}`m` up to degree $`2 n`, a
vector {lean}`ξ` lies in the kernel of the Hankel section of size $`n + 1` exactly when the
polynomial $`\sum_{i \le n} \xi_i X^i` vanishes on the support of {lean}`μ`. -/
theorem RepresentsUpTo.hankelMatrix_mulVec_eq_zero_iff (h : RepresentsUpTo μ m (2 * n))
    {ξ : Fin (n + 1) → ℝ} :
    hankelMatrix m (n + 1) *ᵥ ξ = 0 ↔ ∀ x ∈ μ.support, ∑ i, ξ i * x ^ (i : ℕ) = 0 := by
  -- `ξ ⬝ᵥ H ξ = ∫ p_ξ ^ 2 dμ` vanishes iff `p_ξ ^ 2` vanishes a.e., that is on the support
  set P : ℝ[X] := ∑ i : Fin (n + 1), monomial i (ξ i)
  have hP (x : ℝ) : P.eval x = ∑ i, ξ i * x ^ (i : ℕ) := by simp [P, eval_finsetSum]
  have hint := h.integrable_eval (p := P * P)
    (natDegree_mul_le.trans (by linarith [natDegree_sum_fin_monomial_le ξ]))
  rw [← h.posSemidef_hankelMatrix.dotProduct_mulVec_zero_iff, star_trivial,
    h.dotProduct_hankelMatrix_mulVec]
  simp_rw [← hP, ← eval_mul]
  rw [integral_eq_zero_iff_of_nonneg (fun x => by simpa using mul_self_nonneg (P.eval x)) hint,
    Measure.ae_eq_iff_eqOn_support μ (Polynomial.continuous (P * P)) continuous_zero]
  simp [Set.EqOn]

/-- *The rank of a moment section.* If {lean}`μ` represents {lean}`m` up to degree $`2 n`, the
Hankel section of size $`n + 1` has rank $`\min(n + 1, |\operatorname{supp} \mu|)`, where
$`|\operatorname{supp} \mu|` is the cardinality of the support of {lean}`μ` in {lean}`ℕ∞`. -/
theorem RepresentsUpTo.rank_hankelMatrix_eq_min (h : RepresentsUpTo μ m (2 * n)) :
    ((hankelMatrix m (n + 1)).rank : ℕ∞) = min ((n : ℕ∞) + 1) μ.support.encard := by
  -- the section has the kernel of the Vandermonde matrix of the support, hence the same rank
  set V := rectVandermonde (Subtype.val : μ.support → ℝ) 1 (n + 1)
  have hker : (hankelMatrix m (n + 1)).mulVecLin.ker = V.mulVecLin.ker := by
    ext ξ
    simp [h.hankelMatrix_mulVec_eq_zero_iff, V, funext_iff]
  rw [rank_eq_of_ker_mulVecLin_eq hker, rank_rectVandermonde_one Subtype.val_injective,
    ENat.card_coe_set_eq, Nat.cast_succ]

/-- *The ranks of an atomic moment sequence.* If the weights {lean}`w` are positive on the finite
set {lean}`s`, the Hankel section of size {lean}`N` of the moment sequence
$`k \mapsto \sum_{x \in s} w(x) x^k` of $`\sum_{x \in s} w x \delta_x` has rank $`\min(N, |s|)`. -/
theorem rank_hankelMatrix_sum_mul_pow {s : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ x ∈ s, 0 < w x)
    (N : ℕ) : (hankelMatrix (fun k => ∑ x ∈ s, w x * x ^ k) N).rank = min N s.card := by
  cases N with
  | zero => simpa using rank_le_width (hankelMatrix (fun k => ∑ x ∈ s, w x * x ^ k) 0)
  | succ N =>
    have hsupp := Measure.support_finset_sum_smul_dirac s fun x hx =>
      (ENNReal.ofReal_pos.mpr (hw x hx)).ne'
    have := ((represents_sum_smul_dirac s fun x hx => (hw x hx).le).representsUpTo
      (2 * N)).rank_hankelMatrix_eq_min
    rw [hsupp, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this.trans (Nat.mono_cast.map_min (a := N + 1) (b := s.card)).symm

end Rank

/-- If the Hankel section of size $`k + 1` is not positive definite, any two measures
representing {lean}`m` up to degree $`2 \cdot k` coincide. See Zalar, Theorem 2.4 (i). -/
theorem eq_of_representsUpTo_of_not_posDef {k : ℕ}
    (hm : ¬ (hankelMatrix m (k + 1)).PosDef)
    (hμ : RepresentsUpTo μ m (2 * k)) (hν : RepresentsUpTo ν m (2 * k)) : μ = ν := by
  classical
  rw [posDef_hankelMatrix_iff] at hm
  push Not at hm
  obtain ⟨p, hp, hdeg, hle⟩ := hm
  have hdeg₁ : p.natDegree ≤ k := Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hp).mpr hdeg)
  have hdeg₂ : (p * p).natDegree ≤ 2 * k := natDegree_mul_le.trans (by omega)
  have hzero : rieszFunctional m (p * p) = 0 :=
    le_antisymm hle ((posSemidef_hankelMatrix_iff m (k + 1)).mp hμ.posSemidef_hankelMatrix p hdeg)
  have hnorm (x : ℝ) : ‖p.eval x‖ ^ 2 = (p * p).eval x := by
    rw [Real.norm_eq_abs, sq_abs, pow_two, eval_mul]
  have hroots {ρ : Measure ℝ} (hρ : RepresentsUpTo ρ m (2 * k)) :
      ρ (↑p.roots.toFinset)ᶜ = 0 := by
    apply MeasureTheory.measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero hp
    · simpa only [hnorm] using hρ.integrable_eval hdeg₂
    · simpa only [hnorm, hzero] using hρ.integral_eval hdeg₂
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let : IsFiniteMeasure ν := hν.isFiniteMeasure
  have hcard : p.roots.toFinset.card ≤ k :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hdeg₁)
  refine Measure.ext_of_forall_lt_card_integral_pow_eq_of_support _ (hroots hμ) (hroots hν)
    fun j hj => ?_
  have hj' : j ≤ 2 * k := by omega
  rw [hμ.integral_pow hj', hν.integral_pow hj']

/-! ### Checks -/

/-- For `δ₀ + δ₁`, with moments `2, 1, 1, …`, the sections of size `n + 1` have rank
`min (n + 1) 2`: the ranks of the sections of sizes `1, 2, 3, …` are `1, 2, 2, …`. -/
example (n : ℕ) :
    ((hankelMatrix ((fun k : ℕ => (0 : ℝ) ^ k) + fun k : ℕ => (1 : ℝ) ^ k) (n + 1)).rank : ℕ∞) =
      min ((n : ℕ∞) + 1) 2 := by
  rw [(((represents_dirac 0).add (represents_dirac 1)).representsUpTo
      (2 * n)).rank_hankelMatrix_eq_min]
  simp [Measure.support_add, Set.encard_pair one_ne_zero]

end TauCeti
