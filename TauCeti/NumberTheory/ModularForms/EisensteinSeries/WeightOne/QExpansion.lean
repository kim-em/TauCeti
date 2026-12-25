/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Character
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`q`-expansion of the weight-one Eisenstein series with character

For an arbitrary residue weight $`W`, the coefficients of the weighted weight-one series $`E_1^W`
({name}`TauCeti.EisensteinSeries.weightedE1MF`) at the period $`N` are read off from its double
series below ({forward}`TauCeti.EisensteinSeries.qExpansion_weightedE1MF_coeff`).

For Dirichlet characters $`\psi` modulo $`u` and $`\varphi` modulo $`v` with $`u v \mid N` and the
weight-one parity $`\psi(-1) \varphi(-1) = -1`, we compute the $`q`-expansion of the weight-one
Eisenstein series with character $`E_1^{\psi,\varphi}` ({name}`TauCeti.EisensteinSeries.charE1MF`).
Its constant coefficient is its value at $`i\infty`, an explicit finite sum, and for $`n \ge 1` its
$`n`-th coefficient is $`2 (-2\pi i) / v \sum_{c m = n} \psi(c) \hat{\varphi}(m)`, where
$`\hat{\varphi}(m) = \sum_{r \bmod v} \varphi^{-1}(r) e^{2\pi i r m / v}`: the formula of weight
$`k \ge 3` ({name}`TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff`) at $`k = 1`.
For primitive $`\varphi` this is $`2 (-2\pi i) g(\varphi^{-1}) / v` times the twisted divisor sum
$`\sigma_0^{\psi,\varphi}(n) = \sum_{d \mid n} \psi(n / d) \varphi(d)`. Together with
{name}`TauCeti.EisensteinSeries.qExpansion_charE1MFRaise_coeff` this gives the $`q`-expansions of
the raised series $`E_1^{\psi,\varphi,t}`.

The computation starts from the expansion of the weighted weight-one series in powers of
$`e(z / N) = e^{2\pi i z / N}` ({name}`TauCeti.EisensteinSeries.hasSum_weightedE1_sub_valueAtInfty`)
as the double series $`-2\pi i / N \sum_{c, k \ge 1} w(c, k) e(z / N)^{c k}`, with inner weights
$`w(c, k) = \sum_j (W(c, j) - W(-c, -j)) e(k j / N)`; the coefficient of $`e(z / N)^n` is
$`-2\pi i / N` times the sum of the $`w(c, k)` over the pairs with $`c k = n`. For the character
weight the parity makes the odd part $`W(c, j) - W(-c, -j)` equal to
$`2 \psi(c / v) \varphi^{-1}(j)` when $`v \mid c`, and the sum over $`j` modulo $`N` is the discrete
Fourier transform of $`\varphi^{-1}` pulled back from {forward_lean}`ZMod v`
({name}`ZMod.dft_comp_natCast_val`): with $`L = N / v`, it vanishes unless $`L \mid k`, and is
$`L \hat{\varphi}(k / L)` otherwise. So only the pairs $`(c, k) = (v c', L m)` contribute, with
$`e(z / N)^{c k} = q^{c' m}`, and regrouping by $`n = c' m` gives the coefficients, as in weight
$`k \ge 3`.

## Main results

* {forward}`TauCeti.EisensteinSeries.qExpansion_weightedE1MF_coeff`: the coefficients of $`E_1^W` at
  the period $`N`, for an arbitrary weight $`W`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_charE1MF_coeff`: the coefficients of
  $`E_1^{\psi,\varphi}`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_charE1MF_coeff_of_isPrimitive`: for primitive
  $`\varphi`, the nonconstant coefficients are $`2 (-2\pi i) g(\varphi^{-1}) / v` times the twisted
  divisor sums.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.8.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §7.1, §7.2.
-/

public section

noncomputable section

open Complex ZMod EisensteinSeries ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.EisensteinSeries

variable {u v N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- *The $`q`-expansion of a weighted weight-one series at the period {lean}`N`.* In
$`q_N = e^{2\pi i z / N}`, the constant coefficient of $`E_1^W` is its value at $`i\infty`
({name}`valueAtInfty_weightedE1`), and for $`n \ge 1` its {lean}`n`-th coefficient is
$`-2\pi i / N \sum_{c k = n} \mathcal{F}h_c(-k)`, where $`\mathcal{F}` is the discrete Fourier
transform modulo {lean}`N` and $`h_c(d) = W(c, d) - W(-c, -d)` folds the rows $`c` and $`-c`
together: the formula of weight $`k \ge 3`
({name}`TauCeti.EisensteinSeries.qExpansion_coeff_of_coe_eq_weightedEisensteinSeries`) at $`k = 1`.
-/
theorem qExpansion_weightedE1MF_coeff (W : (Fin 2 → ZMod N) → ℂ) (n : ℕ) :
    (qExpansion N (weightedE1MF W)).coeff n =
      if n = 0 then valueAtInfty (weightedE1 W)
      else -2 * π * I / N * ∑ x ∈ n.divisorsAntidiagonal,
        𝓕 (fun d ↦ W ![(x.1 : ZMod N), d] - W ![-(x.1 : ZMod N), -d]) (-(x.2 : ZMod N)) := by
  -- the inner sums of the double series are discrete Fourier coefficients
  have hw (c k : ℕ) : ∑ j, (W ![(c : ZMod N), j] - W ![-(c : ZMod N), -j]) *
      stdAddChar ((k : ZMod N) * j) =
        𝓕 (fun d ↦ W ![(c : ZMod N), d] - W ![-(c : ZMod N), -d]) (-(k : ZMod N)) := by
    rw [dft_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, mul_comm, mul_neg, neg_neg, mul_comm j]
  refine qExpansion_coeff_of_hasSum_pnat (f := weightedE1MF W) (Nat.cast_pos.mpr (NeZero.pos N))
    (by simp [CongruenceSubgroup.strictPeriods_Gamma]) _ _
    (fun c k ↦ 𝓕 (fun d ↦ W ![(c : ZMod N), d] - W ![-(c : ZMod N), -d]) (-(k : ZMod N)))
    (fun τ ↦ ?_) n
  have hq : Function.Periodic.qParam N τ = cexp (2 * π * I * τ / N) := by
    simp [Function.Periodic.qParam]
  simpa only [hq, hw, coe_weightedE1MF] using hasSum_weightedE1_sub_valueAtInfty W τ

/-- Under the weight-one parity $`\psi(-1) \varphi(-1) = -1`, the odd part of the character weight
at $`(c, j)` is $`2 \psi(c / v) \varphi^{-1}(j)` if $`v \mid c`, and $`0` otherwise. -/
private lemma charWeight_sub_charWeight_neg (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = -1)
    (c : ℕ) (j : ZMod N) :
    charWeight N ψ φ ![(c : ZMod N), j] - charWeight N ψ φ ![-(c : ZMod N), -j] =
      if (v : ℤ) ∣ c then 2 * ψ ((c / v : ℤ) : ZMod u) * φ⁻¹ (j.val : ZMod v) else 0 := by
  have hφ : φ⁻¹ (-1) = φ (-1) := by
    rw [MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, neg_one_mul, neg_neg, map_one])
  have h₁ : ![(c : ZMod N), j] = (↑) ∘ ![(c : ℤ), (j.val : ℤ)] := by
    ext i
    fin_cases i <;> simp
  have h₂ : ![-(c : ZMod N), -j] = (↑) ∘ ![-(c : ℤ), -(j.val : ℤ)] := by
    ext i
    fin_cases i <;> simp
  rw [h₁, h₂, charWeight_intCast ψ φ huv, charWeight_intCast ψ φ huv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.dvd_neg]
  by_cases hc : (v : ℤ) ∣ c
  · simp only [hc, ↓reduceIte]
    rw [Int.neg_ediv_of_dvd hc, Int.cast_neg, ← neg_one_mul ((c / v : ℤ) : ZMod u), map_mul,
      Int.cast_neg, ← neg_one_mul (((j.val : ℤ)) : ZMod v), map_mul, hφ]
    push_cast
    linear_combination (-(ψ ((c / v : ℤ) : ZMod u) * φ⁻¹ (j.val : ZMod v))) * hpar
  · simp [hc]

/-- The inner weight at the pair $`(c, k)` of the double series of the weight-one series of the
character weight ({name}`hasSum_weightedE1_sub_valueAtInfty`, before the factor $`-2\pi i / N` and
before grouping the pairs with the same product $`c k`): it vanishes unless $`v \mid c` and
$`L = N / v` divides {lean}`k`, and then it is $`2 \psi(c / v) L \hat{\varphi}(k / L)`, with
$`\hat{\varphi}(m) = \sum_{r \bmod v} \varphi^{-1}(r) e(r m / v)`. -/
private lemma sum_charWeight_mul_stdAddChar [NeZero v] (huv : u * v ∣ N)
    (hpar : ψ (-1) * φ (-1) = -1) (c k : ℕ) :
    ∑ j : ZMod N, (charWeight N ψ φ ![(c : ZMod N), j] - charWeight N ψ φ ![-(c : ZMod N), -j]) *
        stdAddChar ((k : ZMod N) * j) =
      if (v : ℤ) ∣ c ∧ ((N / v : ℕ) : ℤ) ∣ k then
        2 * ψ ((c / v : ℤ) : ZMod u) *
          ((N / v : ℕ) * 𝓕 ⇑(φ⁻¹) (-((k / (N / v : ℕ) : ℤ) : ZMod v)))
      else 0 := by
  have hsum : ∑ j : ZMod N, φ⁻¹ (j.val : ZMod v) * stdAddChar ((k : ZMod N) * j) =
      𝓕 (fun j : ZMod N ↦ φ⁻¹ (j.val : ZMod v)) ((-(k : ℤ) : ℤ) : ZMod N) := by
    rw [dft_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [charWeight_sub_charWeight_neg ψ φ huv hpar]
  by_cases hc : (v : ℤ) ∣ c
  · simp only [hc, ↓reduceIte, true_and, mul_assoc, ← Finset.mul_sum, hsum,
      dft_comp_natCast_val (dvd_of_mul_left_dvd huv), Int.dvd_neg]
    split_ifs with hk
    · rw [Int.neg_ediv_of_dvd hk, nsmul_eq_mul, Int.cast_neg]
    · rw [mul_zero, mul_zero]
  · simp [hc]

/-- *The weight-one Eisenstein series with character as a double series.* Under the parity
$`\psi(-1) \varphi(-1) = -1`, $`E_1^{\psi,\varphi}(z)` minus its value at $`i\infty` is
$`2 (-2\pi i) / v \sum_{c, m \ge 1} \psi(c) \hat{\varphi}(m) q^{c m}`, with $`q = e^{2\pi i z}`. -/
private lemma hasSum_charE1MF [NeZero v] (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = -1)
    (z : ℍ) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ 2 * (-2 * π * I) / v *
        (ψ (p.1 : ℕ) * 𝓕 ⇑(φ⁻¹) (-((p.2 : ℕ) : ZMod v))) * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2))
      (charE1MF ψ φ huv z - valueAtInfty (weightedE1 (charWeight N ψ φ))) := by
  obtain ⟨L, hN⟩ := dvd_of_mul_left_dvd huv
  have hNL : N / v = L := by rw [hN, Nat.mul_div_cancel_left _ (NeZero.pos v)]
  have hL : 0 < L := Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [hN, h, mul_zero])
  let vP : ℕ+ := ⟨v, NeZero.pos v⟩
  let LP : ℕ+ := ⟨L, hL⟩
  have hvP : (vP : ℕ) = v := rfl
  have hLP : (LP : ℕ) = L := rfl
  have h := hasSum_weightedE1_sub_valueAtInfty (charWeight N ψ φ) z
  simp_rw [sum_charWeight_mul_stdAddChar ψ φ huv hpar, hNL] at h
  rw [coe_charE1MF]
  -- only the pairs `(v c, L m)` contribute
  have hg : Function.Injective fun p : ℕ+ × ℕ+ ↦ (vP * p.1, LP * p.2) :=
    (mul_right_injective vP).prodMap (mul_right_injective LP)
  refine (((hg.hasSum_iff fun x hx ↦ ?_).mpr h)).congr_fun fun p ↦ ?_
  · have hne : ¬((v : ℤ) ∣ ((x.1 : ℕ) : ℤ) ∧ (L : ℤ) ∣ ((x.2 : ℕ) : ℤ)) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mp h₁
      obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.mp h₂
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h ↦ x.1.ne_zero (by rw [hc, h, mul_zero])
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ x.2.ne_zero (by rw [hm, h, mul_zero])
      exact hx ⟨(⟨c, hc0⟩, ⟨m, hm0⟩), Prod.ext (PNat.eq hc.symm) (PNat.eq hm.symm)⟩
    simp only [hne, ↓reduceIte, mul_zero, zero_mul]
  · have hv0 : (v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne v)
    have hL0 : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hL.ne'
    have hN' : (N : ℂ) = v * L := by exact_mod_cast hN
    have hpow : cexp (2 * π * I * z / N) ^ ((v * p.1 : ℕ) * (L * p.2 : ℕ)) =
        cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2) := by
      rw [show (v * p.1 : ℕ) * (L * p.2 : ℕ) = N * (p.1 * p.2) by rw [hN]; ring, pow_mul,
        ← Complex.exp_natCast_mul]
      congr 2
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
    simp only [Function.comp_apply, PNat.mul_coe, hvP, hLP, Nat.cast_mul, dvd_mul_right,
      and_self, ↓reduceIte, Int.mul_ediv_cancel_left _ hv0, Int.mul_ediv_cancel_left _ hL0, hpow]
    push_cast
    rw [hN']
    field_simp [Nat.cast_ne_zero.mpr hL.ne']

/-- *The $`q`-expansion of the weight-one Eisenstein series with character.* For characters
{lean}`ψ` modulo {lean}`u` and {lean}`φ` modulo {lean}`v` with $`u v \mid N` and
$`\psi(-1) \varphi(-1) = -1`, the constant coefficient of $`E_1^{\psi,\varphi}` is its value at
$`i\infty`, $`N^{-1} \sum_a W(a) c_a` with $`W = \operatorname{charWeight}(N, \psi, \varphi)`,
$`c_a = \pi \cot(\pi a_1 / N)` if $`a_0 = 0` and $`c_a = \pi i (2 a_0 / N - 1)` otherwise. For
$`n \ge 1` its {lean}`n`-th coefficient is
$`2 (-2\pi i) / v \sum_{c m = n} \psi(c) \hat{\varphi}(m)`, where
$`\hat{\varphi}(m) = \sum_{r \bmod v} \varphi^{-1}(r) e^{2\pi i r m / v}` is the discrete Fourier
transform of $`\varphi^{-1}` at $`-m`: the formula of weight $`k \ge 3`
({name}`qExpansion_charEisensteinSeriesMF_coeff`) at $`k = 1`. (If the parity condition fails, the
series is zero: {name}`charE1MF_eq_zero`.) -/
theorem qExpansion_charE1MF_coeff [NeZero v] (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = -1)
    (n : ℕ) :
    (qExpansion 1 (charE1MF ψ φ huv)).coeff n =
      if n = 0 then
        (N : ℂ)⁻¹ * ∑ a, charWeight N ψ φ a *
          if (a 0).val = 0 then π * cot (π * ((a 1).val / N))
          else π * I * (2 * (a 0).val / N - 1)
      else 2 * (-2 * π * I) / v *
        ∑ x ∈ n.divisorsAntidiagonal, ψ x.1 * 𝓕 ⇑(φ⁻¹) (-(x.2 : ZMod v)) := by
  rw [qExpansion_coeff_of_hasSum_pnat one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    (valueAtInfty (weightedE1 (charWeight N ψ φ))) (2 * (-2 * π * I) / v)
    (fun c m ↦ ψ c * 𝓕 ⇑(φ⁻¹) (-(m : ZMod v))) (fun τ ↦ ?_) n, valueAtInfty_weightedE1]
  have hq : Function.Periodic.qParam 1 τ = cexp (2 * π * I * τ) := by
    simp [Function.Periodic.qParam]
  simpa only [hq] using hasSum_charE1MF ψ φ huv hpar τ

/-- *The $`q`-expansion of the weight-one Eisenstein series with character, for primitive
{lean}`φ`.* Under the hypotheses of {name}`qExpansion_charE1MF_coeff`, the Fourier transform of
$`\varphi^{-1}` is a multiple of {lean}`φ` by the Gauss sum $`g(\varphi^{-1})`, and for $`n \ge 1`
the {lean}`n`-th coefficient of $`E_1^{\psi,\varphi}` is $`2 (-2\pi i) g(\varphi^{-1}) / v` times
the twisted divisor sum $`\sigma_0^{\psi,\varphi}(n) = \sum_{d \mid n} \psi(n / d) \varphi(d)`. -/
theorem qExpansion_charE1MF_coeff_of_isPrimitive [NeZero v] (huv : u * v ∣ N)
    (hpar : ψ (-1) * φ (-1) = -1) (hφ : φ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (charE1MF ψ φ huv)).coeff n =
      2 * (-2 * π * I) / v * gaussSum φ⁻¹ stdAddChar *
        DirichletCharacter.twistedDivisorSum 0 ψ φ n := by
  have hφ' : (φ⁻¹).IsPrimitive := hφ.inv
  rw [qExpansion_charE1MF_coeff ψ φ huv hpar]
  simp only [hn, ↓reduceIte]
  rw [DirichletCharacter.twistedDivisorSum_apply,
    ← Nat.sum_divisorsAntidiagonal' (f := fun a b : ℕ ↦ ψ a * φ b * (b : ℂ) ^ 0),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hφ'.fourierTransform_eq_inv_mul_gaussSum, inv_inv, neg_neg]
  ring

end TauCeti.EisensteinSeries
