/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudo-division of polynomials

Let $`f, g \in R[X]`, $`m = \operatorname{natDegree}(g)`, $`b = \operatorname{lc}(g)` and
$`\delta = \operatorname{natDegree}(f) + 1 - m` (natural subtraction). Pseudo-division produces
$`q, r \in R[X]` with $`b^{\delta} f = q g + r` and $`\deg r < \deg g` for $`g \ne 0`, without
dividing by $`b`. The algorithm is the division loop in which each step multiplies by $`b` instead
of dividing by it: starting from $`(0, f)`, for $`j = \delta - 1, \ldots, 1, 0`, with $`c` the
coefficient of $`X^{m + j}` in the current remainder, $`q \leftarrow b q + c X^j` and
$`r \leftarrow b r - c X^j g`.

The identity $`b^{\delta} f = q g + r` holds over every ring. Over a commutative ring the remainder
has degree less than $`\deg g` for $`g \ne 0`, the pair $`(q, r)` is the unique such pair when $`b`
is not a zero divisor, and every common divisor of $`f` and $`g` divides $`r`. Pseudo-division
commutes with a ring homomorphism that preserves the degrees of $`f` and of $`g`.

For $`g = 0` the loop runs $`\operatorname{natDegree}(f) + 1` steps, each multiplying the remainder
by $`0`, so the pseudo-remainder is $`0` ({forward}`Polynomial.pseudoRem_zero_right`); the
pseudo-quotient of a nonzero constant $`f` by $`0` is $`f`.

## Main definitions

* {forward}`Polynomial.pseudoDivModAux` applied to $`f`, $`g` and $`k`: the state of the loop after
  $`k` steps.
* {forward}`Polynomial.pseudoQuo` of $`f` by $`g`, {forward}`Polynomial.pseudoRem` of $`f` by $`g`:
  the pseudo-quotient and the pseudo-remainder, the state after $`\delta` steps.
* {forward}`Polynomial.pseudoRemSeq` of $`f` and $`g`: the pseudo-remainder sequence $`p_0 = f`,
  $`p_1 = g`, $`p_{i+2} = \operatorname{pseudoRem}(p_i, p_{i+1})`.

## Main results

* {forward}`Polynomial.C_leadingCoeff_pow_mul_eq`:
  $`\operatorname{lc}(g)^{\delta} f = \operatorname{pseudoQuo}(f, g) \cdot g + \operatorname{pseudoRem}(f, g)`,
  over every ring.
* {forward}`Polynomial.degree_pseudoRem_lt`: $`\deg(\operatorname{pseudoRem}(f, g)) < \deg g` for
  $`g \ne 0`.
* {forward}`Polynomial.eq_pseudoQuo_of_eq`: uniqueness of $`q` and $`r` when $`\operatorname{lc}(g)`
  is not a zero divisor.
* {forward}`Polynomial.dvd_pseudoRem`: a common divisor of $`f` and $`g` divides the
  pseudo-remainder.
* {forward}`Polynomial.map_pseudoQuo_pseudoRem`: base change along a ring homomorphism that
  preserves the degrees of $`f` and of $`g`, and {forward}`Polynomial.map_pseudoRemSeq`: base change
  of the pseudo-remainder sequence along an injective ring homomorphism.
* {forward}`Polynomial.pseudoQuo_eq_divByMonic`, {forward}`Polynomial.pseudoRem_eq_modByMonic`: for
  a monic $`g`, pseudo-division is division with remainder by $`g`.
* {forward}`Polynomial.pseudoQuo_eq_C_mul_div`, {forward}`Polynomial.pseudoRem_eq_C_mul_mod`: over a
  field, the pseudo-quotient is $`lc(g)^{\delta} (f / g)` for $`g \ne 0`, and the pseudo-remainder
  is $`\operatorname{lc}(g)^{\delta} (f \mathbin{\%} g)`.

## References

* N. Bourbaki, _Algebra II, Chapters 4–7_, Springer, 2003, Ch. IV, §1, no. 6, Proposition 10,
  p. A.IV.10.
* B. Mishra, _Algorithmic Algebra_, Springer, 1993, Theorem 5.2.1, p. 168.
* F. Winkler, _Polynomial Algorithms in Computer Algebra_, Springer, 1996, Theorem 2.2.2, p. 40,
  and Definition 2.2.1, p. 41.

The definitions and the results of pseudo-division over a commutative ring are adapted from
B. Braams, lean-POLY ({url}`https://github.com/bjbraams/lean-POLY`), file
POLY/Division/PseudoDivision.lean; the generalization of the identity to every ring, the base
change, the comparison with division with remainder and the pseudo-remainder sequence are new,
written with AI assistance (Claude).
-/

public section

open Polynomial

namespace Polynomial

section Ring

variable {R : Type*} [Ring R]

/-- The pseudo-division loop of {lean}`f` by {lean}`g`: starting from $`(0, f)`, step $`k + 1`
treats the index $`j = \delta - (k + 1)`, where
$`\delta = \operatorname{natDegree}(f) + 1 - \operatorname{natDegree}(g)`, and replaces $`(q, r)` by
$`(lc(g) q + c X^j, lc(g) r - c X^j g)` with $`c` the coefficient of
$`X^{\operatorname{natDegree}(g) + j}` in $`r`. -/
noncomputable def pseudoDivModAux (f g : R[X]) : ℕ → R[X] × R[X]
  | 0 => (0, f)
  | k + 1 =>
    let j := f.natDegree + 1 - g.natDegree - (k + 1)
    let qr := pseudoDivModAux f g k
    let c := qr.2.coeff (g.natDegree + j)
    (C g.leadingCoeff * qr.1 + C c * X ^ j, C g.leadingCoeff * qr.2 - C c * X ^ j * g)

/-- The pseudo-quotient of {lean}`f` by {lean}`g`: the first component of the pseudo-division loop
after {lean}`natDegree f + 1 - natDegree g` steps. -/
noncomputable def pseudoQuo (f g : R[X]) : R[X] :=
  (pseudoDivModAux f g (f.natDegree + 1 - g.natDegree)).1

/-- The pseudo-remainder of {lean}`f` by {lean}`g`: the second component of the pseudo-division loop
after {lean}`natDegree f + 1 - natDegree g` steps. -/
noncomputable def pseudoRem (f g : R[X]) : R[X] :=
  (pseudoDivModAux f g (f.natDegree + 1 - g.natDegree)).2

/-- The pseudo-division loop starts from $`(0, f)`. -/
@[simp]
theorem pseudoDivModAux_zero (f g : R[X]) : pseudoDivModAux f g 0 = (0, f) := by
  rw [pseudoDivModAux]

/-- Step $`k + 1` of the pseudo-division loop, at the index $`j = \delta - (k + 1)`. -/
theorem pseudoDivModAux_succ (f g : R[X]) (k : ℕ) :
    pseudoDivModAux f g (k + 1) =
      (C g.leadingCoeff * (pseudoDivModAux f g k).1 +
          C ((pseudoDivModAux f g k).2.coeff
            (g.natDegree + (f.natDegree + 1 - g.natDegree - (k + 1)))) *
            X ^ (f.natDegree + 1 - g.natDegree - (k + 1)),
        C g.leadingCoeff * (pseudoDivModAux f g k).2 -
          C ((pseudoDivModAux f g k).2.coeff
            (g.natDegree + (f.natDegree + 1 - g.natDegree - (k + 1)))) *
            X ^ (f.natDegree + 1 - g.natDegree - (k + 1)) * g) := by
  rw [pseudoDivModAux]

/-- The defining formula of the pseudo-quotient. -/
theorem pseudoQuo_def (f g : R[X]) :
    pseudoQuo f g = (pseudoDivModAux f g (f.natDegree + 1 - g.natDegree)).1 := (rfl)

/-- The defining formula of the pseudo-remainder. -/
theorem pseudoRem_def (f g : R[X]) :
    pseudoRem f g = (pseudoDivModAux f g (f.natDegree + 1 - g.natDegree)).2 := (rfl)

/-- The pseudo-quotient by zero is the dividend if it is constant, and zero otherwise. -/
@[simp]
theorem pseudoQuo_zero_right (f : R[X]) :
    pseudoQuo f 0 = if f.natDegree = 0 then f else 0 := by
  rw [pseudoQuo_def]
  cases h : f.natDegree with
  | zero => simpa [pseudoDivModAux_succ, h] using (eq_C_of_natDegree_eq_zero h).symm
  | succ => simp [pseudoDivModAux_succ]

/-- The pseudo-remainder of division by the zero polynomial is zero. -/
@[simp]
theorem pseudoRem_zero_right (f : R[X]) : pseudoRem f 0 = 0 := by
  simp [pseudoRem_def, pseudoDivModAux_succ]

/-- The pseudo-quotient of the zero polynomial is zero. -/
@[simp]
theorem pseudoQuo_zero_left (g : R[X]) : pseudoQuo 0 g = 0 := by
  rw [pseudoQuo_def, natDegree_zero, zero_add]
  rcases Nat.eq_zero_or_pos g.natDegree with h | h
  · simp [h, pseudoDivModAux_succ]
  · rw [Nat.sub_eq_zero_of_le h, pseudoDivModAux_zero]

/-- The pseudo-remainder of the zero polynomial is zero. -/
@[simp]
theorem pseudoRem_zero_left (g : R[X]) : pseudoRem 0 g = 0 := by
  rw [pseudoRem_def, natDegree_zero, zero_add]
  rcases Nat.eq_zero_or_pos g.natDegree with h | h
  · simp [h, pseudoDivModAux_succ]
  · rw [Nat.sub_eq_zero_of_le h, pseudoDivModAux_zero]

/-- The pseudo-quotient is zero if the dividend has smaller degree than the divisor. -/
theorem pseudoQuo_of_natDegree_lt {f g : R[X]} (h : f.natDegree < g.natDegree) :
    pseudoQuo f g = 0 := by
  rw [pseudoQuo_def, Nat.sub_eq_zero_of_le h, pseudoDivModAux_zero]

/-- The pseudo-remainder is the dividend if the dividend has smaller degree than the divisor. -/
theorem pseudoRem_of_natDegree_lt {f g : R[X]} (h : f.natDegree < g.natDegree) :
    pseudoRem f g = f := by
  rw [pseudoRem_def, Nat.sub_eq_zero_of_le h, pseudoDivModAux_zero]

/-- The invariant of the pseudo-division loop: after {lean}`k` steps the state $`(q, r)` satisfies
$`lc(g)^k f = q g + r`. -/
theorem C_leadingCoeff_pow_mul_eq_pseudoDivModAux (f g : R[X]) (k : ℕ) :
    C g.leadingCoeff ^ k * f = (pseudoDivModAux f g k).1 * g + (pseudoDivModAux f g k).2 := by
  induction k with
  | zero => rw [pow_zero, one_mul, pseudoDivModAux_zero, zero_mul, zero_add]
  | succ k ih =>
    rw [pseudoDivModAux_succ, pow_succ', mul_assoc, ih]
    noncomm_ring

/-- *The pseudo-division identity.* Over every ring,
$`\operatorname{lc}(g)^{\delta} f = \operatorname{pseudoQuo}(f, g) \cdot g + \operatorname{pseudoRem}(f, g)`
with $`\delta = \operatorname{natDegree}(f) + 1 - \operatorname{natDegree}(g)`. -/
theorem C_leadingCoeff_pow_mul_eq (f g : R[X]) :
    C g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree) * f = pseudoQuo f g * g + pseudoRem f g := by
  rw [pseudoQuo_def, pseudoRem_def]
  exact C_leadingCoeff_pow_mul_eq_pseudoDivModAux f g _

/-- The pseudo-division loop commutes with a ring homomorphism {lean}`φ` that preserves the degrees
of {lean}`f` and of {lean}`g`. -/
theorem map_pseudoDivModAux {S : Type*} [Ring S] (φ : R →+* S) {f g : R[X]}
    (hf : (f.map φ).natDegree = f.natDegree) (hg : (g.map φ).natDegree = g.natDegree) (k : ℕ) :
    Prod.map (map φ) (map φ) (pseudoDivModAux f g k) =
      pseudoDivModAux (f.map φ) (g.map φ) k := by
  have hlc : (g.map φ).leadingCoeff = φ g.leadingCoeff := by
    rw [leadingCoeff, hg, coeff_map, leadingCoeff]
  induction k with
  | zero => rw [pseudoDivModAux_zero, pseudoDivModAux_zero, Prod.map_apply, Polynomial.map_zero]
  | succ k ih =>
    rw [pseudoDivModAux_succ, pseudoDivModAux_succ, ← ih, hf, hg, hlc]
    simp only [Prod.map_fst, Prod.map_snd, Prod.map_apply, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, coeff_map]

/-- *Base change.* Pseudo-division commutes with a ring homomorphism {lean}`φ` that preserves the
degrees of {lean}`f` and of {lean}`g`. -/
theorem map_pseudoQuo_pseudoRem {S : Type*} [Ring S] (φ : R →+* S) {f g : R[X]}
    (hf : (f.map φ).natDegree = f.natDegree) (hg : (g.map φ).natDegree = g.natDegree) :
    (pseudoQuo f g).map φ = pseudoQuo (f.map φ) (g.map φ) ∧
      (pseudoRem f g).map φ = pseudoRem (f.map φ) (g.map φ) := by
  rw [pseudoQuo_def, pseudoRem_def, pseudoQuo_def, pseudoRem_def, hf, hg,
    ← map_pseudoDivModAux φ hf hg]
  simp only [Prod.map_fst, Prod.map_snd, and_self]

/-! ### The pseudo-remainder sequence -/

/-- The pseudo-remainder sequence of {lean}`f` and {lean}`g`: $`p_0 = f`, $`p_1 = g`, and $`p_{i+2}`
is the pseudo-remainder of $`p_i` by $`p_{i+1}`. Since the pseudo-remainder by $`0` is $`0`
({name}`Polynomial.pseudoRem_zero_right`), a zero entry $`p_{i+1} = 0` is followed by
$`p_{i+2} = 0`. -/
noncomputable def pseudoRemSeq (f g : R[X]) : ℕ → R[X]
  | 0 => f
  | 1 => g
  | i + 2 => pseudoRem (pseudoRemSeq f g i) (pseudoRemSeq f g (i + 1))

/-- $`p_0 = f`. -/
@[simp]
theorem pseudoRemSeq_zero (f g : R[X]) : pseudoRemSeq f g 0 = f := by
  rw [pseudoRemSeq]

/-- $`p_1 = g`. -/
@[simp]
theorem pseudoRemSeq_one (f g : R[X]) : pseudoRemSeq f g 1 = g := by
  rw [pseudoRemSeq]

/-- The recursion $`p_{i+2} = \operatorname{pseudoRem}(p_i, p_{i+1})`. -/
theorem pseudoRemSeq_add_two (f g : R[X]) (i : ℕ) :
    pseudoRemSeq f g (i + 2) = pseudoRem (pseudoRemSeq f g i) (pseudoRemSeq f g (i + 1)) := by
  rw [pseudoRemSeq]

/-- *Base change of the pseudo-remainder sequence.* An injective ring homomorphism maps the
pseudo-remainder sequence of {lean}`f` and {lean}`g` to that of the images of {lean}`f` and
{lean}`g`, since it preserves the degree of every polynomial
({name}`Polynomial.map_pseudoQuo_pseudoRem`). -/
theorem map_pseudoRemSeq {S : Type*} [Ring S] (φ : R →+* S) (hφ : Function.Injective φ)
    (f g : R[X]) : ∀ i, (pseudoRemSeq f g i).map φ = pseudoRemSeq (f.map φ) (g.map φ) i
  | 0 => by rw [pseudoRemSeq_zero, pseudoRemSeq_zero]
  | 1 => by rw [pseudoRemSeq_one, pseudoRemSeq_one]
  | i + 2 => by
    rw [pseudoRemSeq_add_two, pseudoRemSeq_add_two, ← map_pseudoRemSeq φ hφ f g i,
      ← map_pseudoRemSeq φ hφ f g (i + 1)]
    exact (map_pseudoQuo_pseudoRem φ (natDegree_map_eq_of_injective hφ _)
      (natDegree_map_eq_of_injective hφ _)).2

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- The degree invariant of the pseudo-division loop: after {lean}`k` steps, the coefficients of the
current remainder vanish from the index $`\operatorname{natDegree}(g) + (\delta - k)` on (natural
subtraction, so from {lean}`natDegree g` on once $`k \ge \delta`). -/
theorem coeff_pseudoDivModAux_eq_zero (f g : R[X]) {k d : ℕ}
    (hd : g.natDegree + (f.natDegree + 1 - g.natDegree - k) ≤ d) :
    (pseudoDivModAux f g k).2.coeff d = 0 := by
  induction k generalizing d with
  | zero =>
    rw [pseudoDivModAux_zero]
    exact coeff_eq_zero_of_natDegree_lt (p := f) (by omega)
  | succ k ih =>
    rw [pseudoDivModAux_succ, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', ite_eq_left (by omega)]
    rcases hd.lt_or_eq with hd | rfl
    · rw [ih (by omega), coeff_eq_zero_of_natDegree_lt (p := g) (by omega)]
      ring
    · rw [Nat.add_sub_cancel]
      exact sub_eq_zero.mpr (mul_comm _ _)

/-- *Degree of the pseudo-remainder.* For $`g \ne 0` the pseudo-remainder of {lean}`f` by {lean}`g`
has degree less than $`\deg g`. -/
theorem degree_pseudoRem_lt (f : R[X]) {g : R[X]} (hg : g ≠ 0) :
    (pseudoRem f g).degree < g.degree := by
  rw [degree_eq_natDegree hg, degree_lt_iff_coeff_zero, pseudoRem_def]
  intro d hd
  exact coeff_pseudoDivModAux_eq_zero f g (by omega)

/-- *Uniqueness of pseudo-division.* If the leading coefficient of {lean}`g` is not a zero divisor
and $`lc(g)^{\delta} f = q g + r` with $`\deg r < \deg g`, then {lean}`q` and {lean}`r` are the
pseudo-quotient and the pseudo-remainder. -/
theorem eq_pseudoQuo_of_eq {f g q r : R[X]} (hb : g.leadingCoeff ∈ nonZeroDivisors R)
    (h : C g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree) * f = q * g + r)
    (hr : r.degree < g.degree) :
    q = pseudoQuo f g ∧ r = pseudoRem f g := by
  nontriviality R
  have hg : g ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hb (by rw [h, leadingCoeff_zero])
  have h' := C_leadingCoeff_pow_mul_eq f g
  have hq : q = pseudoQuo f g := by
    by_contra hne
    have hsub : (q - pseudoQuo f g) * g = pseudoRem f g - r := by
      linear_combination h' - h
    have hlc : (q - pseudoQuo f g).leadingCoeff * g.leadingCoeff ≠ 0 := by
      rw [Ne, mul_right_mem_nonZeroDivisors_eq_zero_iff hb, leadingCoeff_eq_zero]
      exact sub_ne_zero.mpr hne
    have hdeg := degree_mul' hlc
    rw [hsub] at hdeg
    have hlt : (pseudoRem f g - r).degree < g.degree :=
      (degree_sub_le _ _).trans_lt (max_lt (degree_pseudoRem_lt f hg) hr)
    rw [hdeg, degree_eq_natDegree (sub_ne_zero.mpr hne), degree_eq_natDegree hg] at hlt
    exact absurd hlt (by exact_mod_cast Nat.not_lt.mpr (Nat.le_add_left _ _))
  refine ⟨hq, ?_⟩
  rw [hq] at h
  exact add_left_cancel (h.symm.trans h')

/-- Every common divisor of {lean}`f` and {lean}`g` divides the pseudo-remainder of {lean}`f` by
{lean}`g`, since
$`\operatorname{pseudoRem}(f, g) = \operatorname{lc}(g)^{\delta} f - \operatorname{pseudoQuo}(f, g) \cdot g`.
-/
theorem dvd_pseudoRem {d f g : R[X]} (hf : d ∣ f) (hg : d ∣ g) : d ∣ pseudoRem f g :=
  (dvd_add_right (hg.mul_left _)).mp (C_leadingCoeff_pow_mul_eq f g ▸ hf.mul_left _)

/-- For a monic divisor the pseudo-quotient is the quotient {lean}`f /ₘ g` of division with
remainder. -/
theorem pseudoQuo_eq_divByMonic (f : R[X]) {g : R[X]} (hg : g.Monic) :
    pseudoQuo f g = f /ₘ g := by
  nontriviality R
  refine (eq_pseudoQuo_of_eq (hg.leadingCoeff ▸ one_mem _) ?_ (degree_modByMonic_lt f hg)).1.symm
  rw [hg.leadingCoeff, C_1, one_pow, one_mul]
  linear_combination -modByMonic_add_div f g

/-- For a monic divisor the pseudo-remainder is the remainder {lean}`f %ₘ g` of division with
remainder. -/
theorem pseudoRem_eq_modByMonic (f : R[X]) {g : R[X]} (hg : g.Monic) :
    pseudoRem f g = f %ₘ g := by
  have h := C_leadingCoeff_pow_mul_eq f g
  rw [hg.leadingCoeff, C_1, one_pow, one_mul, pseudoQuo_eq_divByMonic f hg] at h
  linear_combination -h - modByMonic_add_div f g

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field, the pseudo-quotient of {lean}`f` by $`g \ne 0` is $`lc(g)^{\delta} (f / g)` with
$`\delta = \operatorname{natDegree}(f) + 1 - \operatorname{natDegree}(g)`. -/
theorem pseudoQuo_eq_C_mul_div (f : K[X]) {g : K[X]} (hg : g ≠ 0) :
    pseudoQuo f g = C (g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree)) * (f / g) := by
  refine (eq_pseudoQuo_of_eq (r := C (g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree)) * (f % g))
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hg)) ?_ ?_).1.symm
  · rw [C_pow]
    linear_combination -C g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree) *
      EuclideanDomain.div_add_mod f g
  · rw [degree_C_mul (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg))]
    exact degree_mod_lt f hg

/-- Over a field, the pseudo-remainder of {lean}`f` by {lean}`g` is
$`\operatorname{lc}(g)^{\delta} (f \mathbin{\%} g)` with
$`\delta = \operatorname{natDegree}(f) + 1 - \operatorname{natDegree}(g)`. For $`g = 0` both sides
are zero. -/
theorem pseudoRem_eq_C_mul_mod (f g : K[X]) :
    pseudoRem f g = C (g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree)) * (f % g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have h := C_leadingCoeff_pow_mul_eq f g
  rw [pseudoQuo_eq_C_mul_div f hg, C_pow] at h
  rw [C_pow]
  linear_combination -h - C g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree) *
    EuclideanDomain.div_add_mod f g

end Field

end Polynomial
