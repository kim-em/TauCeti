/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import scripts.DocRoles

set_option doc.verso true

/-!
# The order of conductor $`f` in the model $`\mathbb{Q}(\sqrt{d})`

Let $`d` be a squarefree integer other than $`1` and $`K = \mathbb{Q}(\sqrt{d})`, i.e.
{forward_lean}`QuadraticAlgebra ℚ d 0`. Write $`\omega = \sqrt{d}` and let $`\omega_D` be the
integral generator of $`\mathcal{O} K`. For each $`f \ge 1`, the order
$`O_f = \mathbb{Z} + f \mathcal{O} K` of conductor $`f`
({name}`TauCeti.GlobalNumberFields.intAddMulOrder`) satisfies

```
O_f = ℤ + ℤ · f ω_D = ℤ[f ω_D].
```

The choice of $`\omega_D` determines the coordinate test for membership in $`O_f`.

* If $`d \not\equiv 1 \pmod{4}`, then $`\omega_D = \omega`. We have $`x \in O_f` iff
  $`\operatorname{re}(x) \in \mathbb{Z}` and $`\operatorname{im}(x) \in f\mathbb{Z}`.
* If $`d \equiv 1 (\operatorname{mod}(4))`, then $`\omega_D = (1 + \omega)/2`. We have $`x \in O_f`
  iff $`\operatorname{re}(x) - \operatorname{im}(x) \in \mathbb{Z}` and
  $`2 \operatorname{im}(x) \in f\mathbb{Z}`.

For $`f = 1` these criteria recover the integrality tests
{name}`QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one` and
{name}`QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one`.

## Main results

* {forward}`QuadraticAlgebra.mem_intAddMulOrder_iff_exists_of_mod_four_ne_one`,
  {forward}`QuadraticAlgebra.mem_intAddMulOrder_iff_exists_of_mod_four_eq_one`: the elements of
  $`O_f` are the $`a + b f \omega_D` with $`a, b \in \mathbb{Z}`.
* {forward}`QuadraticAlgebra.mem_intAddMulOrder_iff_of_mod_four_ne_one`,
  {forward}`QuadraticAlgebra.mem_intAddMulOrder_iff_of_mod_four_eq_one`: the coordinate tests.
* {forward}`QuadraticAlgebra.toSubmodule_intAddMulOrder_eq_span_of_mod_four_ne_one`,
  {forward}`QuadraticAlgebra.toSubmodule_intAddMulOrder_eq_span_of_mod_four_eq_one`:
  $`O_f = \mathbb{Z} + \mathbb{Z} \cdot f \omega_D` as $`\mathbb{Z}`-modules.
* {forward}`QuadraticAlgebra.intAddMulOrder_eq_adjoin_of_mod_four_ne_one`,
  {forward}`QuadraticAlgebra.intAddMulOrder_eq_adjoin_of_mod_four_eq_one`:
  $`O_f = \mathbb{Z}[f \omega_D]`.
* {forward}`QuadraticAlgebra.intAddMulOrder_two_eq_adjoin_omega_of_mod_four_eq_one`:
  $`O_2 = \mathbb{Z}[\sqrt{d}]` when $`d \equiv 1 (\operatorname{mod}(4))`.

## Related results

The general result for number fields with $`\mathcal{O} K = \mathbb{Z} + \mathbb{Z} \theta` is
{name}`TauCeti.GlobalNumberFields.NumberFieldOrder.mem_intAddMulOrder_iff_exists_of_forall_exists`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §7, Lemma 7.2.
-/

public section

open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder

namespace QuadraticAlgebra

variable {d : ℤ} [Fact (¬ IsSquare d)] {f : ℕ} [NeZero f] (hsf : Squarefree d)

/-! ### The case $`d \not\equiv 1 \pmod{4}`: $`O_f = \mathbb{Z} + \mathbb{Z} \cdot f \sqrt{d}` -/

section ModFourNeOne

variable (hd4 : d % 4 ≠ 1)
include hsf hd4

/-- *The order of conductor {lean}`f` in $`\mathbb{Q}(\sqrt{d})`, $`d \not\equiv 1 \pmod{4}`.* Its
elements are the $`a + b f \sqrt{d}` with $`a, b \in \mathbb{Z}`. -/
theorem mem_intAddMulOrder_iff_exists_of_mod_four_ne_one {x : QuadraticAlgebra ℚ (d : ℚ) 0} :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      ∃ a b : ℤ, x = a + b * (f * (ω : QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  rw [mem_intAddMulOrder_iff_exists_of_forall_exists
    (exists_eq_intCast_add_mul_ringOfIntegersEquiv_symm_omega hsf hd4),
    ringOfIntegersEquiv_symm_omega_coe]

/-- For $`d \not\equiv 1 \pmod{4}`, an element {lean}`x` lies in the order of conductor {lean}`f`
exactly when {lean}`x.re` is an integer and {lean}`x.im` is an integer multiple of {lean}`f`. -/
theorem mem_intAddMulOrder_iff_of_mod_four_ne_one (x : QuadraticAlgebra ℚ (d : ℚ) 0) :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      (∃ m : ℤ, x.re = m) ∧ ∃ n : ℤ, x.im = f * n := by
  rw [mem_intAddMulOrder_iff_exists_of_mod_four_ne_one hsf hd4]
  simp [QuadraticAlgebra.ext_iff, mul_comm, exists_and_left, exists_and_right]

/-- *$`O_f = \mathbb{Z} + \mathbb{Z} \cdot f \sqrt{d}`* for $`d \not\equiv 1 \pmod{4}`, as
$`\mathbb{Z}`-modules. -/
theorem toSubmodule_intAddMulOrder_eq_span_of_mod_four_ne_one :
    Subalgebra.toSubmodule (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Submodule.span ℤ {1, (f : QuadraticAlgebra ℚ (d : ℚ) 0) * ω} := by
  rw [toSubmodule_intAddMulOrder_eq_span_of_forall_exists
    (exists_eq_intCast_add_mul_ringOfIntegersEquiv_symm_omega hsf hd4),
    ringOfIntegersEquiv_symm_omega_coe]

/-- *$`O_f = \mathbb{Z}[f \sqrt{d}]`* for $`d \not\equiv 1 \pmod{4}`. -/
theorem intAddMulOrder_eq_adjoin_of_mod_four_ne_one :
    (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Algebra.adjoin ℤ {(f : QuadraticAlgebra ℚ (d : ℚ) 0) * ω} := by
  rw [intAddMulOrder_eq_adjoin_of_forall_exists
    (exists_eq_intCast_add_mul_ringOfIntegersEquiv_symm_omega hsf hd4),
    ringOfIntegersEquiv_symm_omega_coe]

end ModFourNeOne

/-! ### The case $`d \equiv 1 (\operatorname{mod}(4))`:
$`O_f = \mathbb{Z} + \mathbb{Z} \cdot f (1 + \sqrt{d})/2` -/

section ModFourEqOne

variable (hd4 : d % 4 = 1)
include hsf hd4

/-- *The order of conductor {lean}`f` in $`\mathbb{Q}(\sqrt{d})`,
$`d \equiv 1 (\operatorname{mod}(4))`.* Its elements are the $`a + b f (1 + \sqrt{d})/2` with
$`a, b \in \mathbb{Z}`. -/
theorem mem_intAddMulOrder_iff_exists_of_mod_four_eq_one {x : QuadraticAlgebra ℚ (d : ℚ) 0} :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      ∃ a b : ℤ, x = a + b * (f * ((1 + ω) / 2 : QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  rw [mem_intAddMulOrder_iff_exists_of_forall_exists
    (exists_eq_intCast_add_mul_ringOfIntegersEquivHalf_symm_omega hsf hd4),
    ringOfIntegersEquivHalf_symm_omega_coe_eq_one_add_omega_div_two]

/-- For $`d \equiv 1 (\operatorname{mod}(4))`, an element {lean}`x` lies in the order of conductor
{lean}`f` exactly when {lean}`x.re - x.im` is an integer and {lean}`2 * x.im` is an integer multiple
of {lean}`f`. -/
theorem mem_intAddMulOrder_iff_of_mod_four_eq_one (x : QuadraticAlgebra ℚ (d : ℚ) 0) :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      (∃ m : ℤ, x.re - x.im = m) ∧ ∃ n : ℤ, 2 * x.im = f * n := by
  rw [mem_intAddMulOrder_iff_exists_of_mod_four_eq_one hsf hd4, one_add_omega_div_two_eq]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp⟩, ⟨b, by simp; ring⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_⟩
    ext <;> simp
    · linear_combination hm + hn / 2
    · linear_combination hn / 2

/-- *$`O_f = \mathbb{Z} + \mathbb{Z} \cdot f (1 + \sqrt{d})/2`* for
$`d \equiv 1 (\operatorname{mod}(4))`, as $`\mathbb{Z}`-modules. -/
theorem toSubmodule_intAddMulOrder_eq_span_of_mod_four_eq_one :
    Subalgebra.toSubmodule (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Submodule.span ℤ {1, (f : QuadraticAlgebra ℚ (d : ℚ) 0) * ((1 + ω) / 2)} := by
  rw [toSubmodule_intAddMulOrder_eq_span_of_forall_exists
    (exists_eq_intCast_add_mul_ringOfIntegersEquivHalf_symm_omega hsf hd4),
    ringOfIntegersEquivHalf_symm_omega_coe_eq_one_add_omega_div_two]

/-- *$`O_f = \mathbb{Z}[f (1 + \sqrt{d})/2]`* for $`d \equiv 1 (\operatorname{mod}(4))`. -/
theorem intAddMulOrder_eq_adjoin_of_mod_four_eq_one :
    (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Algebra.adjoin ℤ {(f : QuadraticAlgebra ℚ (d : ℚ) 0) * ((1 + ω) / 2)} := by
  rw [intAddMulOrder_eq_adjoin_of_forall_exists
    (exists_eq_intCast_add_mul_ringOfIntegersEquivHalf_symm_omega hsf hd4),
    ringOfIntegersEquivHalf_symm_omega_coe_eq_one_add_omega_div_two]

/-- For $`d \equiv 1 (\operatorname{mod}(4))`, the order of conductor $`2` is
$`\mathbb{Z}[\sqrt{d}]`. -/
theorem intAddMulOrder_two_eq_adjoin_omega_of_mod_four_eq_one :
    (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) 2).toSubalgebra = Algebra.adjoin ℤ {ω} := by
  rw [intAddMulOrder_eq_adjoin_of_mod_four_eq_one hsf hd4, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, ← TauCeti.Algebra.adjoin_sub_one_eq_adjoin,
    add_sub_cancel_left]

end ModFourEqOne

end QuadraticAlgebra
