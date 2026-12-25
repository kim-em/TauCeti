/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Table
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Uniform
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper bound lemma of Diaconis and Shahshahani

For a measure $`\nu` on a finite group $`G`, the *Plancherel sum*
$`\operatorname{plancherelSum}(\nu)` is the sum over the nontrivial irreducible complex characters
$`\chi` of $`\chi(1) \sum_{h,k} \nu(h) \nu(k) \chi(h k^{-1})`, where $`\nu(g)` is the mass
$`\nu(\{g\})`, taken as a real number,. If $`\rho` is a unitary representation affording $`\chi` and
$`\hat{\nu}(\rho) = \sum_g \nu(g) \rho(g)`, the term of $`\chi` is $`\chi(1)` times the trace of
$`\hat{\nu}(\rho) \hat{\nu}(\rho)^*`.

By Plancherel's identity in character form
({name}`TauCeti.sum_characterDegree_mul_sum_sum_mul_irreducibleCharacter_mul_inv`), the sum over all
irreducible characters is $`|G| \sum_g \nu(g)^2`, and the trivial character contributes
$`(\sum_g \nu(g))^2`. For a probability measure this gives Plancherel's identity
$`|G| \sum_g (\nu(g) - 1/|G|)^2 = \operatorname{plancherelSum}(\nu)`, the squared $`\mathcal{l}^2`
distance to the uniform law $`U` in Fourier terms. With the Cauchy–Schwarz bound on total variation
({name}`MeasureTheory.tvDist_sq_le_card_mul_sum_sq`) it gives the *upper bound lemma*
$`4 \|\nu - U\|^2 \le \operatorname{Re}(\operatorname{plancherelSum}(\nu))`, where
$`\|\nu - U\| = \operatorname{tvDist}(\nu, U) / 2` is the total variation distance normalized to lie
in $`[0, 1]`. Bounding the Fourier side of this inequality is how the distance of a random walk on
$`G` to the uniform law is controlled.

## Main definitions

* {forward}`MeasureTheory.Measure.plancherelSum`: the Plancherel sum of a measure on a finite group.

## Main results

* {forward}`MeasureTheory.Measure.plancherelSum_def`: the Plancherel sum as a sum over the
  nontrivial irreducible characters.
* {forward}`MeasureTheory.Measure.plancherelSum_eq_card_mul_sum_sq_sub_sq`: for every measure,
  $`\operatorname{plancherelSum}(\nu) = |G| \sum_g \nu(g)^2 - (\sum_g \nu(g))^2`.
* {forward}`MeasureTheory.Measure.card_mul_sum_sq_sub_inv_card_eq_plancherelSum`: *Plancherel's
  identity* $`|G| \sum_g (\nu(g) - 1/|G|)^2 = \operatorname{plancherelSum}(\nu)` for a probability
  measure.
* {forward}`MeasureTheory.Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum`: the *upper bound
  lemma*
  $`4 (\operatorname{tvDist}(\nu, U) / 2)^2 \le \operatorname{Re}(\operatorname{plancherelSum}(\nu))`
  for a probability measure.

## References

* L. Saloff-Coste, _Random walks on finite groups_, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: (2.9) on p. 269 and
  Theorem 8.1 on p. 317.
* P. Diaconis and M. Shahshahani, _Generating a random permutation with random transpositions_,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* P. Diaconis, _Group representations in probability and statistics_, IMS Lecture Notes 11
  (1988), Chapter 3.
-/

public section

open Finset

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G]

open scoped Classical in
/-- The *Plancherel sum* of a measure {lean}`ν` on a finite group: the sum over the nontrivial
irreducible complex characters $`\chi` of $`\chi(1) \sum_{h,k} \nu(h) \nu(k) \chi(h k^{-1})`, with
$`\nu(g)` given by {lean}`fun g : G => ν.real {g}`. For a unitary representation $`\rho` affording
$`\chi` and $`\hat{\nu}(\rho) = \sum_g \nu(g) \rho(g)`, the term of $`\chi` is $`\chi(1)` times the
trace of $`\hat{\nu}(\rho) \hat{\nu}(\rho)^*`. -/
noncomputable def plancherelSum (ν : Measure G) : ℂ :=
  ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1,
    TauCeti.irreducibleCharacter ℂ i 1 *
      ∑ h, ∑ k, ((ν.real {h} * ν.real {k} : ℝ) : ℂ) * TauCeti.irreducibleCharacter ℂ i (h * k⁻¹)

open scoped Classical in
/-- The Plancherel sum unfolded as the sum over the nontrivial irreducible complex characters
$`\chi` of $`\chi(1) \sum_{h,k} \nu(h) \nu(k) \chi(h k^{-1})`, giving access to the term of each
character. -/
theorem plancherelSum_def (ν : Measure G) :
    plancherelSum ν = ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1,
      TauCeti.irreducibleCharacter ℂ i 1 *
        ∑ h, ∑ k, ((ν.real {h} * ν.real {k} : ℝ) : ℂ) *
          TauCeti.irreducibleCharacter ℂ i (h * k⁻¹) := (rfl)

/-- The Plancherel sum of any measure on a finite group is
$`|G| \sum_g \nu(g)^2 - (\sum_g \nu(g))^2`: the sum over all irreducible characters is
$`|G| \sum_g \nu(g)^2` by Plancherel's identity in character form, and the trivial character
contributes $`(\sum_g \nu(g))^2`. -/
theorem plancherelSum_eq_card_mul_sum_sq_sub_sq (ν : Measure G) :
    plancherelSum ν =
      ((Fintype.card G * ∑ g, ν.real {g} ^ 2 - (∑ g, ν.real {g}) ^ 2 : ℝ) : ℂ) := by
  classical
  set a : G → ℂ := fun g => (ν.real {g} : ℂ) with ha
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ G
  -- The term of index `i` in the sum over all irreducible characters.
  set T : Fin (Nat.card (ConjClasses G)) → ℂ := fun i =>
    TauCeti.irreducibleCharacter ℂ i 1 *
      ∑ h, ∑ k, a h * a k * TauCeti.irreducibleCharacter ℂ i (h * k⁻¹) with hT
  have hall : ∑ i, T i = Fintype.card G * ∑ h, a h ^ 2 := by
    simpa [hT, sq, Nat.card_eq_fintype_card] using
      TauCeti.sum_characterDegree_mul_sum_sum_mul_irreducibleCharacter_mul_inv a a
  -- Only the index `i₀` of the trivial character is excluded from the Plancherel sum.
  have hfilter : ({i | ¬TauCeti.irreducibleCharacter ℂ i ≠ 1} : Finset _) = {i₀} := by
    ext i
    simp only [ne_eq, not_not, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => TauCeti.irreducibleCharacter_injective ℂ (h.trans hi₀.symm),
      fun h => h ▸ hi₀⟩
  have hi₀T : T i₀ = (∑ h, a h) ^ 2 := by
    rw [hT]
    simp only [hi₀, one_mul, mul_one]
    rw [sq, sum_mul_sum]
  have hsplit := sum_filter_add_sum_filter_not univ
    (fun i => TauCeti.irreducibleCharacter ℂ i ≠ 1) T
  rw [hfilter, sum_singleton, hi₀T, hall] at hsplit
  rw [plancherelSum_def]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (eq_sub_of_add_eq hsplit) |>.trans ?_
  · simp [hT, ha]
  · push_cast
    simp [ha]

variable [MeasurableSingletonClass G]

/-- *Plancherel's identity* for a probability measure {lean}`ν` on a finite group: $`|G|` times the
squared $`\mathcal{l}^2` distance $`\sum_g (\nu(g) - 1/|G|)^2` from {lean}`ν` to the uniform law is
the Plancherel sum. -/
theorem card_mul_sum_sq_sub_inv_card_eq_plancherelSum (ν : Measure G) [IsProbabilityMeasure ν] :
    (((Fintype.card G : ℝ) * ∑ g, (ν.real {g} - (Fintype.card G : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) =
      plancherelSum ν := by
  have hsum : ∑ g, ν.real {g} = 1 := by simp
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [plancherelSum_eq_card_mul_sum_sq_sub_sq, hsum]
  congr 1
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsum, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- *The upper bound lemma* of Diaconis and Shahshahani: for a probability measure {lean}`ν` on a
finite group, $`4 \|\nu - U\|^2 \le \operatorname{Re}(\operatorname{plancherelSum}(\nu))`, where
$`U` is the uniform law and $`\|\nu - U\| = \operatorname{tvDist}(\nu, U) / 2` is the total
variation distance normalized to lie in $`[0, 1]`. -/
theorem four_mul_sq_tvDist_div_two_le_re_plancherelSum (ν : Measure G) [IsProbabilityMeasure ν] :
    4 * (tvDist ν (uniformOfFinset univ) / 2) ^ 2 ≤ (plancherelSum ν).re := by
  have hU (g : G) : (uniformOfFinset (univ : Finset G)).real {g} = (Fintype.card G : ℝ)⁻¹ := by
    simp [measureReal_def]
  rw [← card_mul_sum_sq_sub_inv_card_eq_plancherelSum, Complex.ofReal_re]
  calc 4 * (tvDist ν (uniformOfFinset univ) / 2) ^ 2 = tvDist ν (uniformOfFinset univ) ^ 2 := by
        ring
    _ ≤ _ := by simpa [hU] using tvDist_sq_le_card_mul_sum_sq ν (uniformOfFinset univ)

end MeasureTheory.Measure
