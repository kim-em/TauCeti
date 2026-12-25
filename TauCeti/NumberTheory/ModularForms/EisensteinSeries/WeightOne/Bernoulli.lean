/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.QExpansion
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.LValues
import scripts.DocRoles

set_option doc.verso true

/-!
# Bernoulli constant coefficients of the weight-one Eisenstein series with character

For Dirichlet characters $`\psi` modulo $`u` and $`\varphi` modulo $`v` with $`u v \mid N`, the
weight-one parity $`\psi(-1) \varphi(-1) = -1` and $`\varphi` primitive, the constant coefficient of
the weight-one Eisenstein series with character $`E_1^{\psi,\varphi}`
({name}`TauCeti.EisensteinSeries.charE1MF`) is

$`2\pi i g(\varphi^{-1}) / v \cdot (\delta(\varphi) B_1,\psi + \delta(\psi) B_1,\varphi)`,

where $`g(\varphi^{-1})` is the Gauss sum, $`B_1,\chi` the first generalized Bernoulli number and
$`\delta(\chi)` is $`1` if $`\chi` has modulus one and $`0` otherwise. Its nonconstant coefficients
are $`2 (-2\pi i) g(\varphi^{-1}) / v` times the twisted divisor sums
({name}`TauCeti.EisensteinSeries.qExpansion_charE1MF_coeff_of_isPrimitive`), so the series is
$`-2\pi i g(\varphi^{-1}) / v` times
$`\delta(\varphi) L(0, \psi) + \delta(\psi) L(0, \varphi) + 2 \sum_{n \ge 1} \sigma_0^{\psi,\varphi}(n) q^n`,
as $`L(0, \chi) = -B_1,\chi` for a nontrivial character $`\chi`. In weight one, unlike weight
$`k \ge 3`
({name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli")}`TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero`),
both characters can contribute to the constant term. The first character $`\psi` need not be
primitive.

The constant coefficient is the value at $`i\infty`, $`N^{-1} \sum_a W(a) c_a`
({name}`TauCeti.EisensteinSeries.valueAtInfty_weightedE1`), for the character weight $`W`. The
residues $`a = (0, j)` carry the cotangent values $`c_a = \pi \cot(\pi j / N)`, and contribute only
when $`u = 1`. Their sum against $`\varphi^{-1}(j)`
({name}`DirichletCharacter.IsPrimitive.sum_inv_mul_pi_mul_cot`) is computed by the finite Fourier
expansion of the cotangent: the Fourier transform of $`\varphi^{-1}` pulled back to
{forward_lean}`ZMod N` is supported on the multiples of $`N / v`, where primitivity makes it a
multiple of $`\varphi` by the Gauss sum, leaving $`\sum_m m \varphi(m) = v B_1,\varphi`. The
residues with $`a_0 \ne 0` carry $`c_a = \pi i (2 a_0 / N - 1)`, independent of $`a_1`, and the sum
of $`\varphi^{-1}(a_1)` over $`a_1` vanishes unless $`v = 1`; then the $`N` columns $`a_1`
contribute $`\pi i N \sum_{a_0} \psi(a_0) (2 a_0 / N - 1) = 2\pi i N B_1,\psi` to the sum, that is
$`2\pi i B_1,\psi` after the division by $`N`.

## Main results

* {forward}`TauCeti.EisensteinSeries.qExpansion_charE1MF_coeff_zero`: the constant coefficient of
  $`E_1^{\psi,\varphi}`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_charE1MFRaise_coeff_zero`: the raised series
  $`E_1^{\psi,\varphi,t}` has the same constant coefficient.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.8.
* L. C. Washington, _Introduction to Cyclotomic Fields_, Chapter 4, Theorem 4.2.
-/

public section

noncomputable section

open Complex ZMod EisensteinSeries ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.EisensteinSeries

variable {u v N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- The character weight at the residue pair $`(a_0, a_1)`, read off the least nonnegative
representatives. -/
private lemma charWeight_cons (huv : u * v ∣ N) (a₀ a₁ : ZMod N) :
    charWeight N ψ φ ![a₀, a₁] =
      if v ∣ a₀.val then ψ ((a₀.val / v : ℕ) : ZMod u) * φ⁻¹ (a₁.val : ZMod v) else 0 := by
  have h : ![a₀, a₁] = (↑) ∘ ![(a₀.val : ℤ), (a₁.val : ℤ)] := by
    ext i
    fin_cases i <;> simp
  rw [h, charWeight_intCast ψ φ huv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.natCast_dvd_natCast, Int.cast_natCast]
  split_ifs
  · rw [← Int.natCast_div, Int.cast_natCast]
  · rfl

/-- A nontrivial second character makes the character weight sum to zero along each row
{forward_lean}`a₀ = const`. -/
private lemma sum_charWeight_cons_eq_zero [NeZero v] (huv : u * v ∣ N) (hφ : φ ≠ 1)
    (a₀ : ZMod N) : ∑ a₁ : ZMod N, charWeight N ψ φ ![a₀, a₁] = 0 := by
  simp only [charWeight_cons ψ φ huv]
  split_ifs
  · rw [← Finset.mul_sum, sum_comp_natCast_val (dvd_of_mul_left_dvd huv) fun r ↦ φ⁻¹ r,
      MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hφ), smul_zero, mul_zero]
  · exact Finset.sum_const_zero

/-- *The row $`a_0 = 0` of the constant term*: the cotangent values weighted by
$`\psi(0) \varphi^{-1}(a_1)`. It vanishes unless $`u = 1`, and then $`v \ne 1` by the parity
condition. -/
private lemma sum_charWeight_zero_mul_pi_mul_cot [NeZero v] (huv : u * v ∣ N)
    (hpar : ψ (-1) * φ (-1) = -1) (hφ : φ.IsPrimitive) :
    ∑ a₁ : ZMod N, charWeight N ψ φ ![0, a₁] * (π * cot (π * (a₁.val / N))) =
      if u = 1 then N * (2 * π * I / v * gaussSum φ⁻¹ stdAddChar * φ.generalizedBernoulli 1)
      else 0 := by
  simp only [charWeight_cons ψ φ huv, val_zero, dvd_zero, ↓reduceIte, Nat.zero_div]
  split_ifs with hu
  · subst hu
    have hv : v ≠ 1 := by
      rintro rfl
      rw [DirichletCharacter.modOne_eq_one', DirichletCharacter.modOne_eq_one'] at hpar
      norm_num at hpar
    simp only [DirichletCharacter.modOne_eq_one', one_mul]
    exact hφ.sum_inv_mul_pi_mul_cot (dvd_of_mul_left_dvd huv) (mt hφ.eq_one_iff.mp hv)
  · simp [ψ.map_zero' hu]

/-- *The rows $`a_0 \ne 0` of the constant term*, where $`c_a = \pi i (2 a_0 / N - 1)` does not
depend on $`a_1`. They vanish unless $`v = 1`, and then contribute
$`\pi i N \sum_{a_0} \psi(a_0) (2 a_0 / N - 1)`, which is $`2\pi i N B_1,\psi`; the Gauss sum modulo
one is $`1`. -/
private lemma sum_erase_zero_sum_charWeight_mul [NeZero u] [NeZero v] (huv : u * v ∣ N)
    (hpar : ψ (-1) * φ (-1) = -1) (hφ : φ.IsPrimitive) :
    ∑ a₀ ∈ Finset.univ.erase (0 : ZMod N),
        (∑ a₁ : ZMod N, charWeight N ψ φ ![a₀, a₁]) * (π * I * (2 * a₀.val / N - 1)) =
      if v = 1 then N * (2 * π * I / v * gaussSum φ⁻¹ stdAddChar * ψ.generalizedBernoulli 1)
      else 0 := by
  split_ifs with hv
  · subst hv
    have hψ1 : ψ ≠ 1 := by
      rintro rfl
      rw [MulChar.one_apply (isUnit_one.neg), DirichletCharacter.modOne_eq_one'] at hpar
      norm_num at hpar
    have hu : u ≠ 1 := fun h ↦ hψ1 (ψ.level_one' h)
    have hgauss : gaussSum φ⁻¹ stdAddChar = 1 := by
      rw [gaussSum, Fintype.sum_unique, DirichletCharacter.modOne_eq_one', one_mul]
      convert AddChar.map_zero_eq_one (stdAddChar (N := 1)) using 2
    simp only [charWeight_cons ψ φ huv, isUnit_one.dvd, ↓reduceIte, Nat.div_one,
      DirichletCharacter.modOne_eq_one', mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    -- the row `a₀ = 0` would contribute `ψ(0) = 0`
    rw [Finset.sum_erase _ (by simp [ψ.map_zero' hu])]
    have hsum : ∑ a₀ : ZMod N, (N : ℂ) * ψ (a₀.val : ZMod u) * (π * I * (2 * a₀.val / N - 1)) =
        2 * π * I * ∑ a₀ : ZMod N, ψ (a₀.val : ZMod u) * (a₀.val : ℂ) -
          N * (π * I) * ∑ a₀ : ZMod N, ψ (a₀.val : ZMod u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      field_simp
    rw [hsum, ← DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_dvd
      (dvd_of_mul_right_dvd huv) hψ1, sum_comp_natCast_val (dvd_of_mul_right_dvd huv) fun r ↦ ψ r,
      MulChar.sum_eq_zero_of_ne_one hψ1, smul_zero, mul_zero, sub_zero, hgauss]
    push_cast
    ring
  · exact Finset.sum_eq_zero fun a₀ _ ↦ by
      rw [sum_charWeight_cons_eq_zero ψ φ huv (mt hφ.eq_one_iff.mp hv), zero_mul]

/-- *The constant coefficient of the weight-one Eisenstein series with character.* For characters
{lean}`ψ` modulo {lean}`u` and {lean}`φ` modulo {lean}`v` with $`u v \mid N`,
$`\psi(-1) \varphi(-1) = -1` and {lean}`φ` primitive, the constant coefficient of
$`E_1^{\psi,\varphi}` is
$`2\pi i g(\varphi^{-1}) / v \cdot (\delta(\varphi) B_1,\psi + \delta(\psi) B_1,\varphi)`, where
$`\delta(\chi)` is $`1` if $`\chi` has modulus one and $`0` otherwise. With
$`L(0, \chi) = -B_1,\chi` this is
$`-2\pi i g(\varphi^{-1}) / v \cdot (\delta(\varphi) L(0, \psi) + \delta(\psi) L(0, \varphi))`. At
most one of the two terms is nonzero, by the parity condition. -/
theorem qExpansion_charE1MF_coeff_zero [NeZero u] [NeZero v] (huv : u * v ∣ N)
    (hpar : ψ (-1) * φ (-1) = -1) (hφ : φ.IsPrimitive) :
    (qExpansion 1 (charE1MF ψ φ huv)).coeff 0 =
      2 * π * I / v * gaussSum φ⁻¹ stdAddChar *
        ((if v = 1 then ψ.generalizedBernoulli 1 else 0) +
          if u = 1 then φ.generalizedBernoulli 1 else 0) := by
  have hpair (a₀ a₁ : ZMod N) : (Fin.cons a₀ (Fin.cons a₁ finZeroElim) : Fin 2 → ZMod N) =
      ![a₀, a₁] := by
    ext i
    fin_cases i <;> rfl
  rw [qExpansion_charE1MF_coeff ψ φ huv hpar]
  simp only [↓reduceIte]
  -- split the sum over residue pairs into the row `a₀ = 0` and the rows `a₀ ≠ 0`
  rw [← (piFinTwoEquiv fun _ ↦ ZMod N).symm.sum_comp, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, hpair, val_zero, ↓reduceIte]
  have hrows : ∑ a₀ ∈ Finset.univ.erase (0 : ZMod N), ∑ a₁ : ZMod N, charWeight N ψ φ ![a₀, a₁] *
      (if a₀.val = 0 then π * cot (π * (a₁.val / N)) else π * I * (2 * a₀.val / N - 1)) =
      ∑ a₀ ∈ Finset.univ.erase (0 : ZMod N),
        (∑ a₁ : ZMod N, charWeight N ψ φ ![a₀, a₁]) * (π * I * (2 * a₀.val / N - 1)) :=
    Finset.sum_congr rfl fun a₀ ha₀ ↦ by
      simp only [(val_ne_zero a₀).mpr (Finset.ne_of_mem_erase ha₀), ↓reduceIte, Finset.sum_mul]
  rw [hrows, sum_charWeight_zero_mul_pi_mul_cot ψ φ huv hpar hφ,
    sum_erase_zero_sum_charWeight_mul ψ φ huv hpar hφ]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs <;> field_simp <;> ring

/-- *The constant coefficient of the raised weight-one series.* Raising by {lean}`t` substitutes
$`q \mapsto q^t`, so $`E_1^{\psi,\varphi,t}` has the constant coefficient of $`E_1^{\psi,\varphi}`
({name}`qExpansion_charE1MF_coeff_zero`). -/
theorem qExpansion_charE1MFRaise_coeff_zero [NeZero u] [NeZero v] {t : ℕ}
    (htuv : t * (u * v) ∣ N) (hpar : ψ (-1) * φ (-1) = -1) (hφ : φ.IsPrimitive) :
    (qExpansion 1 (charE1MFRaise ψ φ t htuv)).coeff 0 =
      2 * π * I / v * gaussSum φ⁻¹ stdAddChar *
        ((if v = 1 then ψ.generalizedBernoulli 1 else 0) +
          if u = 1 then φ.generalizedBernoulli 1 else 0) := by
  rw [qExpansion_charE1MFRaise_coeff ψ φ htuv 0]
  simpa using qExpansion_charE1MF_coeff_zero ψ φ dvd_rfl hpar hφ

end TauCeti.EisensteinSeries
