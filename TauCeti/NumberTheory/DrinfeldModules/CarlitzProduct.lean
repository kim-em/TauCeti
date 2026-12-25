/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Carlitz products $`\mathcal{l}_d` and $`D_d`

Let $`F` be a finite field with $`q` elements and write $`\theta` for the variable of
$`A = F[\theta]`. For $`d : \mathbb{N}` the Carlitz products are the polynomials

* $`\mathcal{l}_d = \prod_{i=1}^d (\theta - \theta^{q^i})`,
  {forward_lean}`TauCeti.carlitzDenominator F d`, and
* $`D_d = \prod_{j=0}^{d-1} (\theta^{q^d} - \theta^{q^j})`,
  {forward_lean}`TauCeti.carlitzExpDenominator F d`.

They are the denominators of the Carlitz logarithm $`\log_C z = \sum_d z^{q^d} / \mathcal{l}_d` and
of the Carlitz exponential $`e_C z = \sum_d z^{q^d} / D_d`. The products $`\mathcal{l}_d` are also
the denominators of the Carlitz multiple polylogarithms, and by Carlitz's identity
$`\mathcal{l}_d^{-n}` is the sum of $`a^{-n}` over the monic $`a \in A` of degree $`d` when
$`1 \le n \le q`.

Writing $`[i] = \theta^{q^i} - \theta`, we prove $`\mathcal{l}_0 = D_0 = 1`, the recursions
$`\mathcal{l}_{d+1} = \mathcal{l}_d \cdot (\theta - \theta^{q^{d + 1}})` and
$`D_{d+1} = [d + 1] \cdot D_d^q`, and the product formula $`D_d = \prod_{i=1}^d [i]^{q^{d - i}}`. In
particular $`\mathcal{l}_1 = \theta - \theta^q = -D_1`. The polynomial $`D_d` is monic and
$`\mathcal{l}_d` has leading coefficient $`(-1)^d`, so neither vanishes. Their degrees are
$`\deg \mathcal{l}_d = q (q^d - 1) / (q - 1)` and $`\deg D_d = d q^d`. Mathlib's multiplicative
valuation at infinity {name}`RatFunc.inftyValuation` of $`K = F(\theta)` sends a nonzero polynomial
$`p` to {name}`WithZero.exp` of {name}`Polynomial.natDegree` (natDegree) of $`p` in
$`\mathbb{Z}^{m0}`, so $`v_{\infty}(\theta) = \exp 1`, and this says
$`v_{\infty}(\mathcal{l}_d) = \exp (q (q^d - 1) / (q - 1))` and $`v_{\infty}(D_d) = \exp(d(q)^d)`.
Identifying $`\exp 1` with $`q`, these are the absolute values
$`|\mathcal{l}_d|_{\infty} = q^{q (q^d - 1) / (q - 1)}` and $`|D_d|_{\infty} = q^{d q^d}`.

The definitions only use the number {forward_lean}`q = Nat.card F`, so they are stated over any
commutative ring $`F`; the degree computations need $`F` finite and nontrivial, and the recursion
for $`D_d`, which uses that $`a \mapsto a^q` is additive on $`F[\theta]`, needs $`F` to be a finite
field.

## Main definitions

* {forward}`TauCeti.carlitzDenominator` applied to $`F` and $`d`: the product $`\mathcal{l}_d`.
* {forward}`TauCeti.carlitzExpDenominator` applied to $`F` and $`d`: the product $`D_d`.

## Main results

* {forward}`TauCeti.carlitzDenominator_succ`, {forward}`TauCeti.carlitzExpDenominator_succ`: the
  recursions.
* {forward}`TauCeti.carlitzExpDenominator_eq_prod_pow`: $`D_d = \prod_{i=1}^d [i]^{q^{d - i}}`.
* {forward}`TauCeti.natDegree_carlitzDenominator`,
  {forward}`TauCeti.natDegree_carlitzExpDenominator`: the degrees.
* {forward}`TauCeti.inftyValuation_carlitzDenominator`,
  {forward}`TauCeti.inftyValuation_carlitzExpDenominator`: the valuations at infinity.

## References

* G. W. Anderson, D. S. Thakur, _Tensor powers of the Carlitz module and zeta values_,
  Ann. of Math. 132 (1990), §1.1.
* G. W. Anderson, D. S. Thakur, *Multizeta values for $`F_q[t]`, their period interpretation,
  and relations between them*, Int. Math. Res. Pap. 2009, §1.1.
-/

public section

namespace TauCeti

open Polynomial Finset

section CommRing

variable (F : Type*) [CommRing F]

/-- The Carlitz product $`\mathcal{l}_d = \prod_{i=1}^d (\theta - \theta^{q^i})` in $`F[\theta]`,
where $`q` is the cardinality of {lean}`F`. It is the denominator of the {lean}`d`-th coefficient of
the Carlitz logarithm. -/
noncomputable def carlitzDenominator (d : ℕ) : F[X] :=
  ∏ i ∈ range d, (X - X ^ Nat.card F ^ (i + 1))

/-- The Carlitz product $`D_d = \prod_{j=0}^{d-1} (\theta^{q^d} - \theta^{q^j})` in $`F[\theta]`,
where $`q` is the cardinality of {lean}`F`. It is the denominator of the {lean}`d`-th coefficient of
the Carlitz exponential. -/
noncomputable def carlitzExpDenominator (d : ℕ) : F[X] :=
  ∏ j ∈ range d, (X ^ Nat.card F ^ d - X ^ Nat.card F ^ j)

theorem carlitzDenominator_def (d : ℕ) :
    carlitzDenominator F d = ∏ i ∈ range d, (X - X ^ Nat.card F ^ (i + 1)) :=
  (rfl)

theorem carlitzExpDenominator_def (d : ℕ) :
    carlitzExpDenominator F d = ∏ j ∈ range d, (X ^ Nat.card F ^ d - X ^ Nat.card F ^ j) :=
  (rfl)

@[simp]
theorem carlitzDenominator_zero : carlitzDenominator F 0 = 1 := by
  simp [carlitzDenominator]

@[simp]
theorem carlitzExpDenominator_zero : carlitzExpDenominator F 0 = 1 := by
  simp [carlitzExpDenominator]

/-- The recursion $`\mathcal{l}_{d+1} = \mathcal{l}_d \cdot (\theta - \theta^{q^{d + 1}})`. -/
theorem carlitzDenominator_succ (d : ℕ) :
    carlitzDenominator F (d + 1) =
      carlitzDenominator F d * (X - X ^ Nat.card F ^ (d + 1)) := by
  simp only [carlitzDenominator, prod_range_succ]

@[simp]
theorem carlitzDenominator_one : carlitzDenominator F 1 = X - X ^ Nat.card F := by
  simp [carlitzDenominator_succ]

@[simp]
theorem carlitzExpDenominator_one : carlitzExpDenominator F 1 = X ^ Nat.card F - X := by
  simp [carlitzExpDenominator]

end CommRing

section Finite

variable (F : Type*) [CommRing F] [Nontrivial F] [Finite F]

/-- The {lean}`j`-th factor $`\theta^{q^d} - \theta^{q^j}` of $`D_d` is monic of degree $`q^d`. -/
private theorem carlitzExpDenominator_factor {d j : ℕ} (hj : j ∈ range d) :
    (X ^ Nat.card F ^ d - X ^ Nat.card F ^ j : F[X]).Monic ∧
      (X ^ Nat.card F ^ d - X ^ Nat.card F ^ j : F[X]).natDegree = Nat.card F ^ d := by
  have h : Nat.card F ^ j < Nat.card F ^ d :=
    Nat.pow_lt_pow_right Finite.one_lt_card (mem_range.mp hj)
  exact ⟨monic_X_pow_sub (by rw [degree_X_pow]; exact_mod_cast h),
    (natDegree_sub_eq_left_of_natDegree_lt (by simpa using h)).trans (natDegree_X_pow _)⟩

/-- The product $`D_d` is monic. -/
theorem monic_carlitzExpDenominator (d : ℕ) : (carlitzExpDenominator F d).Monic :=
  monic_prod_of_monic _ _ fun _ hj ↦ (carlitzExpDenominator_factor F hj).1

theorem carlitzExpDenominator_ne_zero (d : ℕ) : carlitzExpDenominator F d ≠ 0 :=
  (monic_carlitzExpDenominator F d).ne_zero

/-- The degree of $`D_d` is $`d \cdot q^d`. -/
theorem natDegree_carlitzExpDenominator (d : ℕ) :
    (carlitzExpDenominator F d).natDegree = d * Nat.card F ^ d := by
  rw [carlitzExpDenominator,
    natDegree_prod_of_monic _ _ fun _ hj ↦ (carlitzExpDenominator_factor F hj).1,
    sum_congr rfl fun _ hj ↦ (carlitzExpDenominator_factor F hj).2]
  simp

/-- The {lean}`i`-th factor $`\theta - \theta^{q^{i + 1}}` of $`\mathcal{l}_d` has leading
coefficient $`-1` and degree $`q^{i + 1}`. -/
private theorem carlitzDenominator_factor (i : ℕ) :
    (X - X ^ Nat.card F ^ (i + 1) : F[X]).leadingCoeff = -1 ∧
      (X - X ^ Nat.card F ^ (i + 1) : F[X]).natDegree = Nat.card F ^ (i + 1) := by
  have h := carlitzExpDenominator_factor F (d := i + 1) (j := 0) (by simp)
  simp only [pow_zero, pow_one] at h
  rw [← neg_sub, leadingCoeff_neg, natDegree_neg, h.1.leadingCoeff]
  exact ⟨rfl, h.2⟩

/-- The product of the leading coefficients of the factors of $`\mathcal{l}_d` is $`(-1)^d`. -/
private theorem prod_leadingCoeff_carlitzDenominator_factor (d : ℕ) :
    ∏ i ∈ range d, (X - X ^ Nat.card F ^ (i + 1) : F[X]).leadingCoeff = (-1) ^ d := by
  simp [(carlitzDenominator_factor F _).1]

private theorem prod_leadingCoeff_carlitzDenominator_factor_ne_zero (d : ℕ) :
    ∏ i ∈ range d, (X - X ^ Nat.card F ^ (i + 1) : F[X]).leadingCoeff ≠ 0 := by
  rw [prod_leadingCoeff_carlitzDenominator_factor]
  exact (isUnit_neg_one.pow d).ne_zero

/-- The leading coefficient of $`\mathcal{l}_d` is $`(-1)^d`. -/
theorem leadingCoeff_carlitzDenominator (d : ℕ) :
    (carlitzDenominator F d).leadingCoeff = (-1) ^ d := by
  rw [carlitzDenominator,
    leadingCoeff_prod' _ _ (prod_leadingCoeff_carlitzDenominator_factor_ne_zero F d),
    prod_leadingCoeff_carlitzDenominator_factor]

theorem carlitzDenominator_ne_zero (d : ℕ) : carlitzDenominator F d ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_carlitzDenominator]
  exact (isUnit_neg_one.pow d).ne_zero

/-- The degree of $`\mathcal{l}_d` is $`q (q^d - 1) / (q - 1) = q + q^2 + \cdots + q^d`. -/
theorem natDegree_carlitzDenominator (d : ℕ) :
    (carlitzDenominator F d).natDegree =
      Nat.card F * (Nat.card F ^ d - 1) / (Nat.card F - 1) := by
  rw [carlitzDenominator,
    natDegree_prod' _ _ (prod_leadingCoeff_carlitzDenominator_factor_ne_zero F d),
    sum_congr rfl fun i _ ↦ (carlitzDenominator_factor F i).2]
  simp_rw [pow_succ', ← mul_sum, Nat.geomSum_eq Finite.one_lt_card]
  exact (Nat.mul_div_assoc _ (Nat.sub_one_dvd_pow_sub_one _ _)).symm

end Finite

section Field

variable (F : Type*) [Field F] [Finite F]

/-- The recursion $`D_{d+1} = [d + 1] \cdot D_d^q`, where $`[i] = \theta^{q^i} - \theta`. -/
theorem carlitzExpDenominator_succ (d : ℕ) :
    carlitzExpDenominator F (d + 1) =
      (X ^ Nat.card F ^ (d + 1) - X) * carlitzExpDenominator F d ^ Nat.card F := by
  have := Fintype.ofFinite F
  -- Raising to the `q`-th power is the Frobenius endomorphism of the `F`-algebra `F[X]`.
  have hfrob (a b : F[X]) : (a - b) ^ Nat.card F = a ^ Nat.card F - b ^ Nat.card F := by
    simpa [Nat.card_eq_fintype_card] using map_sub (FiniteField.frobeniusAlgHom F F[X]) a b
  rw [carlitzExpDenominator, prod_range_succ', carlitzExpDenominator, ← prod_pow, mul_comm]
  simp only [hfrob, ← pow_mul, ← pow_succ, pow_zero, pow_one]

/-- The product formula $`D_d = \prod_{i=1}^d [i]^{q^{d - i}}`, where
$`[i] = \theta^{q^i} - \theta`, written with $`i` replaced by $`d - i`. -/
theorem carlitzExpDenominator_eq_prod_pow (d : ℕ) :
    carlitzExpDenominator F d =
      ∏ i ∈ range d, (X ^ Nat.card F ^ (d - i) - X) ^ Nat.card F ^ i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [carlitzExpDenominator_succ, ih, prod_range_succ', ← prod_pow, mul_comm]
    simp [← pow_mul, ← pow_succ]

variable [DecidableEq (RatFunc F)]

/-- The valuation of $`\mathcal{l}_d` at infinity:
$`v_{\infty}(\mathcal{l}_d) = \exp (q (q^d - 1) / (q - 1))` in $`\mathbb{Z}^{m0}`, which corresponds
to the absolute value $`|\mathcal{l}_d|_{\infty} = q^{q (q^d - 1) / (q - 1)}`. -/
theorem inftyValuation_carlitzDenominator (d : ℕ) :
    RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) (carlitzDenominator F d)) =
      WithZero.exp ((Nat.card F * (Nat.card F ^ d - 1) / (Nat.card F - 1) : ℕ) : ℤ) := by
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial F
    (carlitzDenominator_ne_zero F d), natDegree_carlitzDenominator]

/-- The valuation of $`D_d` at infinity: $`v_{\infty}(D_d) = \exp(d(q)^d)` in $`\mathbb{Z}^{m0}`,
which corresponds to the absolute value $`|D_d|_{\infty} = q^{d q^d}`. -/
theorem inftyValuation_carlitzExpDenominator (d : ℕ) :
    RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) (carlitzExpDenominator F d)) =
      WithZero.exp ((d * Nat.card F ^ d : ℕ) : ℤ) := by
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial F
    (carlitzExpDenominator_ne_zero F d), natDegree_carlitzExpDenominator]

end Field

end TauCeti
