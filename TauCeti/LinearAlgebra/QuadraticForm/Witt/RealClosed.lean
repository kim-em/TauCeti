/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Quaternion
public import TauCeti.LinearAlgebra.QuadraticForm.Real
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Clifford
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Data.Nat.Choose.Lucas
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clifford invariant over ordered real closed fields and $`\mathbb{R}`

Over an ordered real closed field $`K`, every Witt class equals the integer cast of its signature
$`\sigma = \operatorname{signature}(x) \in \mathbb{Z}`
({name (full := TauCeti.WittRing.intCast_signature)}`WittRing.intCast_signature`). Combined with
eightfold periodicity of the Clifford invariant along multiples of $`\langle1\rangle`
($`8 \in I(K)^3`), the Clifford invariant of any Witt class or regular quadratic form depends only
on $`\sigma \bmod 8`:

* $`c(x) = [(-1, -1)]` when $`\sigma \bmod 8 \in \{3, 4, 5, 6\}`, and
* $`c(x) = 1` when $`\sigma \bmod 8 \in \{0, 1, 2, 7\}`.

On $`\langle1, \ldots, 1\rangle` of rank $`n` ($`\sigma = n`), this generalizes the sum-of-squares
computation in
{module -checked}`TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Clifford.Real`, reproducing
the Bott-periodic pattern $`1, 1, [\mathbb{H}], [\mathbb{H}], [\mathbb{H}], [\mathbb{H}], 1, 1` for
$`n = 1, \ldots, 8`, governed solely by the $`C(n + 1, 4)` exponent of Lam's comparison (Lam
V.3.20).

The formula also illustrates how additivity behaves over $`\mathbb{R}` when only one summand lies in
$`I(\mathbb{R})^2`: $`4 \in I(\mathbb{R})^2` and $`3 \notin I(\mathbb{R})^2` still satisfy
$`c(4 + 3) = 1 = [\mathbb{H}] \cdot [\mathbb{H}]`. For the general semireal failure of additivity
$`c(2 + 1) \ne c(2) \cdot c(1)`, see {module}`TauCeti.LinearAlgebra.QuadraticForm.Witt.Clifford`;
for why
$`(\operatorname{rank}, \operatorname{discr}, \operatorname{hasseInvariant}, \operatorname{cliffordInvariant})`
does not classify regular forms over any semireal field ($`\langle1, 1, 1, 1\rangle` vs.
$`\langle-1, -1, -1, -1\rangle`), see
{name}`TauCeti.RegularFormClass.four_nsmul_one_ne_four_nsmul_mk_rankOne_neg_one` and
{name}`TauCeti.RegularFormClass.cliffordInvariant_four_nsmul_mk_rankOne`.

## Main results

* {forward}`TauCeti.WittRing.cliffordInvariant_eq_ite_signature`,
  {forward}`TauCeti.RegularFormClass.cliffordInvariant_eq_ite_signature`, and
  {forward}`QuadraticForm.cliffordInvariant_formClass_eq_ite_signature`: eightfold-periodic formula
  for the Clifford invariant over an ordered real closed field.
* {forward}`TauCeti.cliffordInvariant_formClass_realSignatureForm`: the Clifford invariant of the
  real normal form $`p\langle1\rangle \bot q\langle-1\rangle` is $`[\mathbb{H}[\mathbb{R}]]` when
  $`(p - q) \bmod 8 \in \{3, 4, 5, 6\}` and $`1` otherwise.

## References

* T. Y. Lam, _Introduction to Quadratic Forms over Fields_ (2005), Chapter V, §3, Theorems 3.4 and
  3.20, and Caution on p. 120.
-/

public section

open QuadraticMap QuadraticForm TauCeti

namespace TauCeti

section IsRealClosed

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
  [IsRealClosed K]

namespace WittRing

/-- Over an ordered real closed field, the Clifford invariant of a Witt class {lean}`x` is
$`[(-1, -1)]^{C((\operatorname{signature}(x) \bmod 8) + 1, 4)}`. -/
theorem cliffordInvariant_eq_pow_choose_emod_signature (x : WittRing K) :
    cliffordInvariant x =
      BrauerGroup.quaternionClass (-1 : Kˣ) (-1) ^ ((signature x % 8).toNat + 1).choose 4 := by
  conv_lhs => rw [← intCast_signature x]
  exact cliffordInvariant_intCast (signature x)

/-- *Closed formula for the Clifford invariant on $`W(K)` over an ordered real closed field*:
$`c(x)` equals $`[(-1, -1)]` when {lean}`signature x % 8 ∈ ({3, 4, 5, 6} : Set ℤ)` and $`1`
otherwise. -/
theorem cliffordInvariant_eq_ite_signature (x : WittRing K) :
    cliffordInvariant x =
      if 3 ≤ signature x % 8 ∧ signature x % 8 ≤ 6 then
        BrauerGroup.quaternionClass (-1 : Kˣ) (-1)
      else 1 := by
  have h0 : 0 ≤ signature x % 8 := Int.emod_nonneg _ (by norm_num)
  have _ : signature x % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have hc : ((signature x % 8).toNat + 1).choose 4 % 2 =
      ((signature x % 8).toNat + 1) / 4 % 2 := by
    simpa [Nat.ModEq] using
      Choose.choose_pow_mul_modEq_choose_div_nat (p := 2) ((signature x % 8).toNat + 1) 2 1
  have heven : Even (((signature x % 8).toNat + 1).choose 4) ↔
      ¬(3 ≤ signature x % 8 ∧ signature x % 8 ≤ 6) := by
    rw [Nat.even_iff, hc]
    omega
  rw [cliffordInvariant_eq_pow_choose_emod_signature, BrauerGroup.quaternionClass_pow]
  simp only [heven, ite_not]

/-- Over an ordered real closed field, the Clifford invariant of a Witt class is trivial if and
only if its signature modulo $`8` lies outside $`\{3, 4, 5, 6\}` (that is, $`< 3` or $`= 7`). -/
theorem cliffordInvariant_eq_one_iff_signature (x : WittRing K) :
    cliffordInvariant x = 1 ↔ signature x % 8 < 3 ∨ signature x % 8 = 7 := by
  have h0 : 0 ≤ signature x % 8 := Int.emod_nonneg _ (by norm_num)
  have _ : signature x % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  rw [cliffordInvariant_eq_ite_signature]
  split_ifs with h
  · exact ⟨fun h1 => absurd h1 BrauerGroup.quaternionClass_neg_one_neg_one_ne_one,
      fun h' => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- Over an ordered real closed field, the Clifford invariant of a Witt class equals $`[(-1, -1)]`
if and only if {lean}`3 ≤ signature x % 8 ∧ signature x % 8 ≤ 6`. -/
theorem cliffordInvariant_eq_neg_one_neg_one_iff_signature (x : WittRing K) :
    cliffordInvariant x = BrauerGroup.quaternionClass (-1 : Kˣ) (-1) ↔
      3 ≤ signature x % 8 ∧ signature x % 8 ≤ 6 := by
  rw [cliffordInvariant_eq_ite_signature]
  split_ifs with h
  · simp [h]
  · simp [h, BrauerGroup.quaternionClass_neg_one_neg_one_ne_one.symm]

end WittRing

namespace RegularFormClass

/-- *Closed formula for the Clifford invariant of a regular-form class over an ordered real closed
field*: $`c(x)` is $`[(-1, -1)]` when {lean}`signature x % 8 ∈ ({3, 4, 5, 6} : Set ℤ)` and $`1`
otherwise. -/
theorem cliffordInvariant_eq_ite_signature (x : RegularFormClass K) :
    cliffordInvariant x =
      if 3 ≤ signature x % 8 ∧ signature x % 8 ≤ 6 then
        BrauerGroup.quaternionClass (-1 : Kˣ) (-1)
      else 1 := by
  rw [← WittRing.cliffordInvariant_wittClass, WittRing.cliffordInvariant_eq_ite_signature,
    WittRing.signature_wittClass]

/-- Over an ordered real closed field, the Clifford invariant of a regular-form class is trivial if
and only if {lean}`signature x % 8 < 3 ∨ signature x % 8 = 7`. -/
theorem cliffordInvariant_eq_one_iff_signature (x : RegularFormClass K) :
    cliffordInvariant x = 1 ↔ signature x % 8 < 3 ∨ signature x % 8 = 7 := by
  rw [← WittRing.cliffordInvariant_wittClass, WittRing.cliffordInvariant_eq_one_iff_signature,
    WittRing.signature_wittClass]

/-- Over an ordered real closed field, the Clifford invariant of a regular-form class equals
$`[(-1, -1)]` if and only if {lean}`3 ≤ signature x % 8 ∧ signature x % 8 ≤ 6`. -/
theorem cliffordInvariant_eq_neg_one_neg_one_iff_signature (x : RegularFormClass K) :
    cliffordInvariant x = BrauerGroup.quaternionClass (-1 : Kˣ) (-1) ↔
      3 ≤ signature x % 8 ∧ signature x % 8 ≤ 6 := by
  rw [← WittRing.cliffordInvariant_wittClass,
    WittRing.cliffordInvariant_eq_neg_one_neg_one_iff_signature, WittRing.signature_wittClass]

end RegularFormClass

end IsRealClosed

end TauCeti

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
  [IsRealClosed K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- Over an ordered real closed field, the Clifford invariant of a regular quadratic form {lean}`Q`
is $`[(-1, -1)]` when {lean}`((sigPos Q : ℤ) - sigNeg Q) % 8 ∈ ({3, 4, 5, 6} : Set ℤ)` and $`1`
otherwise. -/
theorem cliffordInvariant_formClass_eq_ite_signature (Q : _root_.QuadraticForm K M)
    (hQ : Q.Nondegenerate) :
    RegularFormClass.cliffordInvariant (formClass Q hQ) =
      if 3 ≤ ((sigPos Q : ℤ) - sigNeg Q) % 8 ∧ ((sigPos Q : ℤ) - sigNeg Q) % 8 ≤ 6 then
        BrauerGroup.quaternionClass (-1 : Kˣ) (-1)
      else 1 := by
  rw [RegularFormClass.cliffordInvariant_eq_ite_signature, signature_formClass]

end QuadraticForm

namespace TauCeti

open scoped _root_.Quaternion

/-! ### Specialization to $`\mathbb{R}` and worked example -/

/-- The Clifford invariant of the real normal form $`p\langle1\rangle \bot q\langle-1\rangle` is
$`[\mathbb{H}[\mathbb{R}]]` when $`(p - q) \bmod 8 \in \{3, 4, 5, 6\}` and $`1` otherwise. -/
@[simp]
theorem cliffordInvariant_formClass_realSignatureForm (p q : ℕ) :
    RegularFormClass.cliffordInvariant
        (formClass (realSignatureForm p q) (nondegenerate_realSignatureForm p q)) =
      if 3 ≤ ((p : ℤ) - q) % 8 ∧ ((p : ℤ) - q) % 8 ≤ 6 then
        BrauerGroup.mk (CSA.of ℝ ℍ[ℝ])
      else 1 := by
  rw [QuadraticForm.cliffordInvariant_formClass_eq_ite_signature, sigPos_realSignatureForm,
    sigNeg_realSignatureForm, BrauerGroup.quaternionClass_neg_one_neg_one_real]

section Examples

/-- *Mixed-summand `I²` additivity over `ℝ`.* Only one summand needs to lie in `I(ℝ)²` for the
Clifford invariant to be additive: `4 ∈ I(ℝ)²` while `3 ∉ I(ℝ)²`, and both have Clifford invariant
`[ℍ[ℝ]]`, while `4 + 3 = 7` has trivial Clifford invariant `1 = [ℍ[ℝ]] · [ℍ[ℝ]]`. -/
example :
    let H := BrauerGroup.mk (CSA.of ℝ ℍ[ℝ])
    (4 : WittRing ℝ) ∈ fundamentalIdeal ℝ ^ 2 ∧
      (3 : WittRing ℝ) ∉ fundamentalIdeal ℝ ^ 2 ∧
      WittRing.cliffordInvariant (4 : WittRing ℝ) = H ∧
      WittRing.cliffordInvariant (3 : WittRing ℝ) = H ∧
      WittRing.cliffordInvariant ((4 : WittRing ℝ) + 3) = 1 := by
  have hnot3 : (3 : WittRing ℝ) ∉ fundamentalIdeal ℝ ^ 2 := by
    norm_num [mem_fundamentalIdeal_pow_iff_dvd_signature]
  have h4 : WittRing.cliffordInvariant (4 : WittRing ℝ) = BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]) := by
    rw [← BrauerGroup.quaternionClass_neg_one_neg_one_real,
      WittRing.cliffordInvariant_eq_neg_one_neg_one_iff_signature]
    norm_num
  have h3 : WittRing.cliffordInvariant (3 : WittRing ℝ) = BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]) := by
    rw [← BrauerGroup.quaternionClass_neg_one_neg_one_real,
      WittRing.cliffordInvariant_eq_neg_one_neg_one_iff_signature]
    norm_num
  have h7 : WittRing.cliffordInvariant ((4 : WittRing ℝ) + 3) = 1 := by
    rw [WittRing.cliffordInvariant_add_of_mem_fundamentalIdeal_sq four_mem_fundamentalIdeal_sq,
      h4, h3, ← BrauerGroup.quaternionClass_neg_one_neg_one_real, ← pow_two,
      BrauerGroup.quaternionClass_sq]
  exact ⟨four_mem_fundamentalIdeal_sq, hnot3, h4, h3, h7⟩

end Examples

end TauCeti
