/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the sign of the functional equation

The eta product $`f = \eta(z)^2 \eta(11z)^2` is a cusp form of weight $`2` on $`\Gamma_1(11)` with
trivial character. The inversion law $`\eta(-1/\tau)^2 = -i\tau \, \eta(\tau)^2` at $`\tau` and at
$`11\tau` gives $`f \mid W_{11} = -f` for the normalized Fricke operator $`W_{11}`, an involution in
even weight. The functional equation $`\Lambda(f, k - s) = i^k \varepsilon \Lambda(f, s)` of an
eigenform with eigenvalue $`\varepsilon`
({name (scope := "TauCeti.NumberTheory.ModularForms.LFunction.Sign")}`TauCeti.CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul`)
then has sign $`i^2 (-1) = +1`.

As $`S_2(11, 1) \cong S_2(\Gamma_0(11))` has dimension $`1`, a newform of level $`11` and weight
$`2` with trivial character is a multiple of $`f`. So its Fricke sign is $`-1`, and its coefficient
at the bad prime $`11` is $`a_{11} = -(-1) = 1`
({name}`HeckeRing.GL2.Newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul`). There is such a
newform ({name}`TauCeti.Examples.Nebentypus.card_newform_eleven`), and it is $`f` itself
({forward (full := TauCeti.Examples.FrickeSign.exists_newform_toCuspForm_eq_etaEleven)}`exists_newform_toCuspForm_eq_etaEleven`):
as $`f = q E(q)^2 E(q^{11})^2` for the Euler function $`E`
({name}`TauCeti.ModularForm.qExpansion_etaQuotient_prime`), its first coefficient is $`a_1 = 1`
({forward (full := TauCeti.Examples.FrickeSign.qExpansion_etaEleven_coeff_one)}`qExpansion_etaEleven_coeff_one`),
as for a newform.

At level one the Fricke matrix {lean}`!![0, -1; 1, 0]` is $`S \in \operatorname{SL}(2, \mathbb{Z})`
and the normalizer is $`1`, so the normalized Fricke operator $`\mathcal{W}_1` fixes every form
({name}`TauCeti.normalizedFrickeOperatorCusp_level_one`): $`\mathcal{W}_1 \Delta = \Delta`. In
weight $`12` it squares to $`(-1)^{12} = 1`, so $`\mathcal{W}_1(\mathcal{W}_1 \Delta)` is $`\Delta`,
not $`-\Delta`. With Fricke eigenvalue $`+1` the functional equation
$`\Lambda(\Delta, 12 - s) = i^{12} \Lambda(\Delta, s)` has sign $`i^{12} \cdot 1 = +1`.
-/

public section

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm
open scoped MatrixGroups

namespace TauCeti.Examples.FrickeSign

/-- The exponents of $`\eta(z)^2 \eta(11z)^2` sum to twice the weight $`2`. -/
theorem sum_exponents : ∑ δ ∈ Nat.divisors 11, (fun _ ↦ (2 : ℤ)) δ = 2 * 2 := by
  simp [Nat.prime_eleven.divisors]

/-- The order condition at $`\infty`: $`24 \mid 1 \cdot 2 + 11 \cdot 2`. -/
theorem dvd_sum_divisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 11, (δ : ℤ) * (fun _ ↦ (2 : ℤ)) δ := by
  simp [Nat.prime_eleven.divisors]

/-- The order condition at $`0`: $`24 \mid 11 \cdot 2 + 1 \cdot 2`. -/
theorem dvd_sum_codivisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 11, ((11 / δ : ℕ) : ℤ) * (fun _ ↦ (2 : ℤ)) δ := by
  simp [Nat.prime_eleven.divisors]

/-- $`\eta(z)^2 \eta(11z)^2` vanishes at every cusp. -/
theorem etaQuotientOrder_pos :
    ∀ d ∈ Nat.divisors 11, 0 < etaQuotientOrder 11 (fun _ ↦ 2) d := by
  simp only [Nat.prime_eleven.divisors, Finset.mem_insert, Finset.mem_singleton,
    etaQuotientOrder_def]
  rintro d (rfl | rfl) <;> norm_num [Finset.sum_pair]

/-- The eta product $`\eta(z)^2 \eta(11z)^2`, a cusp form of weight $`2` on $`\Gamma_1(11)`. -/
noncomputable def etaEleven : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2 :=
  etaQuotientCuspForm 11 (fun _ ↦ 2) 2 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents
    etaQuotientOrder_pos

/-- The character of $`\eta(z)^2 \eta(11z)^2` is trivial: it is a product of squares of Kronecker
symbols. -/
theorem etaQuotientChar_eleven :
    etaQuotientChar 11 (fun _ ↦ 2) 2 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents = 1 := by
  ext u
  set d : ℤ := ((u : ZMod 11).val : ℤ) with hd
  have h11 : Int.gcd 11 d = 1 := by
    rw [(Nat.cast_ofNat : ((11 : ℕ) : ℤ) = 11).symm, hd, Int.gcd_natCast_natCast]
    exact (ZMod.val_coe_unit_coprime u).symm
  rw [etaQuotientChar_apply sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents u (d := d) (by simp [hd]),
    Nat.prime_eleven.divisors, Finset.prod_pair (by norm_num)]
  simp only [zpow_ofNat, Nat.cast_one, Nat.cast_ofNat, sq_intCast_kroneckerSym_eq_one h11,
    sq_intCast_kroneckerSym_eq_one (by simp : Int.gcd (-1) d = 1),
    sq_intCast_kroneckerSym_eq_one (by simp : Int.gcd 1 d = 1)]
  simp

/-- $`\eta(z)^2 \eta(11z)^2` lies in $`S_2(11)` with trivial character. -/
theorem etaEleven_mem_cuspFormCharSpace : etaEleven ∈ cuspFormCharSpace 2 1 :=
  etaQuotientChar_eleven ▸ etaQuotientCuspForm_mem_cuspFormCharSpace 11 _ 2 _ _ _ _

/-- $`\eta(z)^2 \eta(11z)^2` has Fricke eigenvalue $`-1`: by the inversion law of $`\eta`,
$`f(-1/(11\tau)) = -11 \tau^2 f(\tau)`. -/
theorem normalizedFrickeOperatorCusp_etaEleven :
    normalizedFrickeOperatorCusp (N := 11) 2 etaEleven = (-1 : ℂ) • etaEleven := by
  have hdet : 0 < (frickeGL ℝ 11 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  ext τ
  have hden : UpperHalfPlane.denom (frickeGL ℝ 11) τ = 11 * τ := by
    simp [UpperHalfPlane.denom, coe_frickeGL]
  have h1 := eta_neg_one_div_sq (by simpa using τ.im_pos : 0 < ((11 : ℂ) * τ).im)
  have h2 := eta_neg_one_div_sq τ.im_pos
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h3 : (11 : ℂ) * (-1 / (11 * τ)) = -1 / τ := by field_simp
  simp only [coe_normalizedFrickeOperatorCusp, atkinLehnerNormalizer_weight_two, one_smul]
  rw [ModularForm.slash_apply_of_det_pos _ hdet]
  simp only [etaEleven, coe_etaQuotientCuspForm, smul_apply]
  rw [coe_frickeGL_smul]
  simp [etaQuotient_apply, Nat.prime_eleven.divisors, hden, h1, h2, h3]
  field_simp
  linear_combination (η τ ^ 2 * η (11 * τ) ^ 2) * I_sq

/-- `𝒲₁₁² = 1` in weight `2`. -/
example : Function.Involutive (normalizedFrickeOperatorCusp (N := 11) 2) :=
  normalizedFrickeOperatorCusp_involutive even_two

/-- The functional equation of `η(z)² η(11z)²` has sign `i² (-1) = +1`. -/
example (s : ℂ) :
    CuspForm.frickeCompletedL etaEleven (Nat.toPNat 11 (NeZero.pos 11)) (2 - s) =
      CuspForm.frickeCompletedL etaEleven (Nat.toPNat 11 (NeZero.pos 11)) s := by
  simpa using CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul etaEleven
    normalizedFrickeOperatorCusp_etaEleven s

/-- $`\eta(z)^2 \eta(11z)^2` is not zero. -/
theorem etaEleven_ne_zero : etaEleven ≠ 0 :=
  etaQuotientCuspForm_ne_zero _ _ _ _ _ _ _

section LevelEleven

open HeckeRing.GL2

/-- A newform of level $`11` and weight $`2` with trivial character is a multiple of
$`\eta(z)^2 \eta(11z)^2`. -/
theorem exists_smul_etaEleven_eq_toCuspForm (g : Newform 11 2) (hχ : g.χ = 1) :
    ∃ c : ℂ, c • etaEleven = g.toCuspForm := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨etaEleven, etaEleven_mem_cuspFormCharSpace⟩ : cuspFormCharSpace (N := 11) 2 1)
    (by simpa using etaEleven_ne_zero)).mp Nebentypus.finrank_cuspFormCharSpace_one_eleven
    ⟨g.toCuspForm, hχ ▸ g.mem_charSpace⟩
  exact ⟨c, congr_arg Subtype.val hc⟩

/-- A newform of level $`11`, weight $`2` and trivial character has $`a_{11} = 1`. -/
theorem qExpansion_coeff_eleven_eq_one_of_χ_eq_one (g : Newform 11 2) (hχ : g.χ = 1) :
    (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff 11 = 1 := by
  obtain ⟨c, hg⟩ := exists_smul_etaEleven_eq_toCuspForm g hχ
  have hW : normalizedFrickeOperatorCusp 2 g.toCuspForm = (-1 : ℂ) • g.toCuspForm := by
    rw [← hg, map_smul, normalizedFrickeOperatorCusp_etaEleven, smul_comm]
  have ha := g.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ Nat.prime_eleven dvd_rfl
    (by norm_num)
  rw [g.atkinLehnerSign_self hχ,
    g.frickeSign_eq_of_normalizedFrickeOperatorCusp_eq_smul hχ hW] at ha
  simpa using ha

/-- $`\eta(z)^2 \eta(11z)^2 = q + \cdots`: its first $`q`-expansion coefficient is $`1`. -/
theorem qExpansion_etaEleven_coeff_one : (UpperHalfPlane.qExpansion 1 etaEleven).coeff 1 = 1 := by
  rw [etaEleven, coe_etaQuotientCuspForm, qExpansion_etaQuotient_prime Nat.prime_eleven
    (r := fun _ ↦ 2) (a := 2) (b := 2) (m := 1) rfl rfl (by norm_num), pow_one,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- *$`\eta(z)^2 \eta(11z)^2` is a newform*: the newform of level $`11`, weight $`2` and trivial
character exists, and its cusp form is $`\eta(z)^2 \eta(11z)^2`. -/
theorem exists_newform_toCuspForm_eq_etaEleven :
    ∃ g : Newform 11 2, g.χ = 1 ∧ g.toCuspForm = etaEleven := by
  obtain ⟨⟨g, hχ⟩⟩ := (Nat.card_pos_iff.1 (Nebentypus.card_newform_eleven ▸ one_pos)).1
  obtain ⟨c, hg⟩ := exists_smul_etaEleven_eq_toCuspForm g hχ
  have h₁ := g.qExpansion_coeff_one
  rw [← hg, FunLike.coe_smul,
    _root_.ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map 11),
    PowerSeries.coeff_smul, qExpansion_etaEleven_coeff_one, smul_eq_mul, mul_one] at h₁
  exact ⟨g, hχ, by rw [← hg, h₁, one_smul]⟩

end LevelEleven

section LevelOne

open HeckeRing.GL2

/-- At full level one `𝒲₁ Δ = Δ`. In weight `12`, `𝒲₁` is an involution, so `𝒲₁ (𝒲₁ Δ) ≠ -Δ`. -/
example : normalizedFrickeOperatorCusp (N := 1) 12 discriminantNewform.toCuspForm =
      discriminantNewform.toCuspForm ∧
    Function.Involutive (normalizedFrickeOperatorCusp (N := 1) 12) ∧
    normalizedFrickeOperatorCusp (N := 1) 12
      (normalizedFrickeOperatorCusp (N := 1) 12 discriminantNewform.toCuspForm) ≠
        -discriminantNewform.toCuspForm := by
  have hinv := normalizedFrickeOperatorCusp_involutive (N := 1) (k := 12) (by decide)
  refine ⟨normalizedFrickeOperatorCusp_level_one _, hinv, ?_⟩
  rw [hinv]
  intro h
  have h₁ := discriminantNewform.qExpansion_coeff_one
  have h₂ : (UpperHalfPlane.qExpansion 1 ⇑(-discriminantNewform.toCuspForm)).coeff 1 = -1 := by
    rw [FunLike.coe_neg, ModularForm.qExpansion_neg one_pos (one_mem_strictPeriods_Gamma1_map 1),
      map_neg, h₁]
  rw [← h, h₁] at h₂
  norm_num at h₂

/-- For `Δ`, weight `12` and Fricke eigenvalue `+1` give the sign `i¹² · 1 = +1`:
`Λ(Δ, 12 - s) = Λ(Δ, s)`. -/
example (s : ℂ) :
    CuspForm.frickeCompletedL discriminantNewform.toCuspForm (Nat.toPNat 1 (NeZero.pos 1))
        (12 - s) =
      CuspForm.frickeCompletedL discriminantNewform.toCuspForm (Nat.toPNat 1 (NeZero.pos 1)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    discriminantNewform.toCuspForm (ε := 1)
    (by rw [one_smul, normalizedFrickeOperatorCusp_level_one]) s
  have hI : I ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = ((4 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, I_pow_four, one_pow]
  simpa [hI] using h

end LevelOne

end TauCeti.Examples.FrickeSign
