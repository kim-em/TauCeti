/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import scripts.DocRoles

set_option doc.verso true

/-!
# Period-algebra presentations of quadratic rings of integers

For any quadratic number field $`K` of discriminant $`D = \operatorname{discr}(K)`, Stickelberger's
congruence gives {forward_lean}`D % 4 = 0 ∨ D % 4 = 1`, so
{forward_lean}`QuadraticAlgebra ℤ (D / 4) (D % 4)` has discriminant $`D`
({name}`QuadraticAlgebra.discr_ediv_emod`). Comparing discriminants with the $`\mathbb{Z}[\theta]` /
$`\mathbb{Z}[(1 + \theta)/2]` presentations from
{module}`TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers` yields a $`\mathbb{Z}`-algebra
isomorphism
$`\mathcal{O}_K \simeq_{\mathbb{Z}\text{-alg}} \operatorname{QuadraticAlgebra}(\mathbb{Z}, D / 4, D \% 4)`
({forward}`TauCeti.NumberField.exists_ringOfIntegers_periodAlgEquiv`).

When an odd integer $`m` divides $`D`, translating the generator when
$`D \equiv 1 (\operatorname{mod}(4))` yields a shifted presentation
$`\mathcal{O}_K \simeq_{\mathbb{Z}\text{-alg}} \operatorname{QuadraticAlgebra}(\mathbb{Z}, a, b)` of
discriminant $`D` with $`m \mid a` and $`m \mid b`
({forward}`TauCeti.NumberField.exists_ringOfIntegers_algEquiv_of_odd_dvd_discr`), providing the
$`(0, 0)` reduction modulo $`3` required at ramified level $`3`.

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §§2, 4.
* D. A. Cox, _Primes of the Form x² + ny²_, §7.
-/

public section

open Module NumberField

namespace TauCeti.NumberField

/-- *Period-algebra presentation of {lean}`𝓞 K`*: for any quadratic number field {lean}`K` of
discriminant $`D = \operatorname{discr}(K)`, {lean}`𝓞 K` admits a $`\mathbb{Z}`-algebra isomorphism
onto the canonical integral quadratic algebra {forward_lean}`QuadraticAlgebra ℤ (D / 4) (D % 4)`. -/
theorem exists_ringOfIntegers_periodAlgEquiv {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) :
    Nonempty (𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)) := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  by_cases hd4 : d % 4 = 1
  · have hdisc : discr K = d := discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4
    have hD4 : discr K % 4 = 0 ∨ discr K % 4 = 1 := Or.inr (hdisc.symm ▸ hd4)
    obtain ⟨e₂⟩ :=
      (QuadraticAlgebra.nonempty_algEquiv_int_iff_discr_eq (a := (d - 1) / 4) (b := 1) hD4).mpr <|
        by rw [hdisc, QuadraticAlgebra.discr_def]; omega
    exact ⟨(ringOfIntegersAlgEquivHalfGen hmin hgen hsf hd4).trans e₂⟩
  · have hdisc : discr K = 4 * d := discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4
    have hD4 : discr K % 4 = 0 ∨ discr K % 4 = 1 := Or.inl (by rw [hdisc]; omega)
    obtain ⟨e₂⟩ :=
      (QuadraticAlgebra.nonempty_algEquiv_int_iff_discr_eq (a := d) (b := 0) hD4).mpr <|
        by rw [hdisc, QuadraticAlgebra.discr_def]; ring
    exact ⟨(ringOfIntegersAlgEquivGen hmin hgen hsf hd4).trans e₂⟩

/-- *Shifted period-algebra presentation divisible by an odd divisor of {lean}`discr K`*: for any
quadratic number field {lean}`K` and odd integer {lean}`m` dividing {lean}`discr K`, {lean}`𝓞 K`
admits a $`\mathbb{Z}`-algebra isomorphism onto {forward_lean}`QuadraticAlgebra ℤ a b` of
discriminant {lean}`discr K` with $`m \mid a` and $`m \mid b` (taking {lean}`(discr K / 4, 0)` when
{lean}`4 ∣ discr K`, and {lean}`((discr K - m ^ 2) / 4, m)` when
$`\operatorname{discr}(K) \equiv 1 (\operatorname{mod}(4))`). -/
theorem exists_ringOfIntegers_algEquiv_of_odd_dvd_discr {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {m : ℤ} (hm : Odd m) (hdvd : m ∣ discr K) :
    ∃ a b : ℤ, Nonempty (𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) ∧
      QuadraticAlgebra.discr a b = discr K ∧ m ∣ a ∧ m ∣ b := by
  obtain ⟨e⟩ := exists_ringOfIntegers_periodAlgEquiv hK
  have hcop : IsCoprime m 4 := by
    simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hm.isCoprime_two.pow_right (n := 2)
  rcases NumberField.discr_emod_four_eq_zero_or_one K with h0 | h1
  · obtain ⟨e₂⟩ := (QuadraticAlgebra.nonempty_algEquiv_int_iff_discr_eq
      (a := discr K / 4) (b := 0) (Or.inl h0)).mpr (by rw [QuadraticAlgebra.discr_def]; omega)
    refine ⟨discr K / 4, 0, ⟨e.trans e₂.symm⟩, ?_, ?_, dvd_zero m⟩
    · rw [QuadraticAlgebra.discr_def]; omega
    · exact hcop.dvd_of_dvd_mul_left (by rw [show 4 * (discr K / 4) = discr K by omega]; exact hdvd)
  · have hm4 : m ^ 2 % 4 = 1 := by
      obtain ⟨k, rfl⟩ := hm
      have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
    obtain ⟨e₂⟩ := (QuadraticAlgebra.nonempty_algEquiv_int_iff_discr_eq
      (a := (discr K - m ^ 2) / 4) (b := m) (Or.inr h1)).mpr
      (by rw [QuadraticAlgebra.discr_def]; omega)
    refine ⟨(discr K - m ^ 2) / 4, m, ⟨e.trans e₂.symm⟩, ?_, ?_, dvd_rfl⟩
    · rw [QuadraticAlgebra.discr_def]; omega
    · refine hcop.dvd_of_dvd_mul_left ?_
      rw [show 4 * ((discr K - m ^ 2) / 4) = discr K - m ^ 2 by omega]
      exact dvd_sub hdvd (dvd_pow_self m two_ne_zero)

end TauCeti.NumberField
