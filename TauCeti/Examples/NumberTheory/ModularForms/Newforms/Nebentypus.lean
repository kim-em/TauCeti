/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.SturmBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the old and new parts of $`S_2(N, 1)` at levels $`11`, $`22` and $`27`

The old part of $`S_k(N, \chi)` is spanned by the level raises $`V_d S_k(M, \chi_M)` from the proper
divisor levels $`M` of $`N` ({name}`TauCeti.cuspFormsOld_inf_cuspFormCharSpace_eq_iSup`), and
$`S_k(N, \chi)` is the direct sum of its old and new parts, so that their dimensions add up
({name}`TauCeti.finrank_cuspFormCharSpace_eq_add`). In weight two and trivial nebentypus, the genus
formula gives $`\dim S_2(11, 1) = \dim S_2(\Gamma_0(11)) = 1` and
$`\dim S_2(22, 1) = \dim S_2(\Gamma_0(22)) = 2`
({forward (full := TauCeti.Examples.Nebentypus.finrank_cuspFormCharSpace_one_eleven)}`finrank_cuspFormCharSpace_one_eleven`,
{forward (full := TauCeti.Examples.Nebentypus.finrank_cuspFormCharSpace_one_twentyTwo)}`finrank_cuspFormCharSpace_one_twentyTwo`):

* At level $`11` the only proper divisor level is $`1`, where $`S_2(1) = 0` since
  $`2 \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(1)] < 12`
  ({name}`CuspForm.eq_zero_of_mul_index_lt_twelve`), so the old part of $`S_2(11, 1)` is zero
  ({forward (full := TauCeti.Examples.Nebentypus.cuspFormsOld_inf_cuspFormCharSpace_eleven)}`cuspFormsOld_inf_cuspFormCharSpace_eleven`)
  and its new part has dimension $`1`
  ({forward (full := TauCeti.Examples.Nebentypus.newDimension_eleven)}`newDimension_eleven`).
  Allowing $`M = N`, the sum of the raises $`V_d S_2(M, \psi)` over all $`d \cdot M \mid 11` and the
  characters $`\psi` that pull back to the trivial character has dimension $`1`
  ({forward (full := TauCeti.Examples.Nebentypus.finrank_iSup_levelRaise_eleven)}`finrank_iSup_levelRaise_eleven`),
  since its term $`V_1 S_2(11, 1)` is all of $`S_2(11, 1)`.
* At level $`22`, the newform $`f` of level $`11` gives the old forms $`f(z)` and $`f(2z)`, with
  leading terms $`q` and $`q^2`
  ({forward (full := TauCeti.Examples.Nebentypus.trunc_qExpansion_levelRaise_one_eleven)}`trunc_qExpansion_levelRaise_one_eleven`
  and
  {forward (full := TauCeti.Examples.Nebentypus.trunc_qExpansion_levelRaise_two_eleven)}`trunc_qExpansion_levelRaise_two_eleven`,
  by {name}`HeckeRing.GL2.Newform.trunc_qExpansion_levelRaise`). They are independent
  ({forward (full := TauCeti.Examples.Nebentypus.linearIndependent_levelRaise_eleven)}`linearIndependent_levelRaise_eleven`)
  and span the old part of $`S_2(22, 1)`
  ({forward (full := TauCeti.Examples.Nebentypus.exists_span_levelRaise_eq_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo)}`exists_span_levelRaise_eq_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo`),
  which has dimension $`2`
  ({forward (full := TauCeti.Examples.Nebentypus.finrank_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo)}`finrank_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo`),
  so its new part has dimension $`0`
  ({forward (full := TauCeti.Examples.Nebentypus.newDimension_twentyTwo)}`newDimension_twentyTwo`).

* At level $`27`, the genus formula gives dimensions $`0`, $`0` and $`1` at levels $`3`, $`9` and
  $`27`. The second-difference formula at prime powers
  ({name}`TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_prime_pow_add_two`) then
  gives $`1 - 2 \cdot 0 + 0 = 1` normalized newform of trivial character
  ({forward (full := TauCeti.Examples.Nebentypus.card_newform_twentySeven)}`card_newform_twentySeven`).

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, §5.6 and Theorem 5.8.3.
-/

public section

open Module CongruenceSubgroup Matrix.SpecialLinearGroup HeckeRing.GL2 UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.Examples.Nebentypus

/-! ### Level $`11` -/

/-- *$`S_2(11, 1)` has dimension $`1`*: it is $`S_2(\Gamma_0(11))`, of dimension the genus of
$`X_0(11)`. -/
@[simp]
theorem finrank_cuspFormCharSpace_one_eleven :
    finrank ℂ (cuspFormCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ)) = 1 := by
  rw [(cuspFormCharSpaceOneEquiv 11 2).finrank_eq,
    Examples.Dimension.finrank_cuspForm_Gamma0_eleven_two]

/-- *There are no old forms of weight two and trivial nebentypus at level $`11`*: the only
proper divisor level is $`1`, and $`S_2(1) = 0`. -/
@[simp]
theorem cuspFormsOld_inf_cuspFormCharSpace_eleven :
    cuspFormsOld 11 2 ⊓ cuspFormCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ) = ⊥ := by
  refine le_bot_iff.mp (cuspFormsOld_inf_cuspFormCharSpace_le fun M d _ h hM _ _ g _ ↦ ?_)
  obtain rfl : M = 1 :=
    ((Nat.dvd_prime (by decide)).1 ((Dvd.intro_left d rfl).trans h)).resolve_right hM
  rw [CuspForm.eq_zero_of_mul_index_lt_twelve (by simp [Gamma1_index]) g, CuspForm.levelRaise_zero]
  exact zero_mem _

/-- *The new part of $`S_2(11, 1)` has dimension $`1`*: it is all of
$`S_2(11, 1) \cong S_2(\Gamma_0(11))`. -/
@[simp]
theorem newDimension_eleven : newDimension 11 = 1 := by
  have h := finrank_cuspFormCharSpace_eq_add 2 (1 : (ZMod 11)ˣ →* ℂˣ)
  rw [finrank_cuspFormCharSpace_one_eleven, cuspFormsOld_inf_cuspFormCharSpace_eleven,
    finrank_bot, zero_add] at h
  rw [newDimension_def, ← h]

/-- *Allowing $`M = N` would give old dimension $`1`*: the sum of the level raises
$`V_d S_2(M, \psi)` over all $`d \cdot M \mid 11`, the term $`M = N = 11` included, and over the
characters $`\psi` modulo $`M` that pull back to the trivial character modulo $`11`, has dimension
$`1`. It is all of $`S_2(11, 1)`, since its term $`V_1 S_2(11, 1)` is. -/
theorem finrank_iSup_levelRaise_eleven :
    finrank ℂ ↥(⨆ (M : ℕ) (d : ℕ) (h : d * M ∣ 11) (ψ : (ZMod M)ˣ →* ℂˣ)
      (_ : (1 : (ZMod 11)ˣ →* ℂˣ) = ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h))),
        haveI : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
        (cuspFormCharSpace 2 ψ).map
          (CuspForm.levelRaiseₗ (k := 2) d (Gamma1_map_le_conjAct_scaleGL_of_dvd h))) = 1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_le_of_eq ?_ finrank_cuspFormCharSpace_one_eleven
    apply Submodule.finrank_mono
    refine iSup_le fun M ↦ iSup_le fun d ↦ iSup_le fun h ↦ iSup_le fun ψ ↦ iSup_le fun hψ ↦ ?_
    have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
    rintro _ ⟨g, hg, rfl⟩
    rw [CuspForm.levelRaiseₗ_apply, hψ]
    exact CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd h ψ hg
  · have h₁ : 1 * 11 ∣ 11 := (one_mul 11).dvd
    calc 1 = finrank ℂ ((cuspFormCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ)).map
          (CuspForm.levelRaiseₗ (k := 2) 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h₁))) := by
          rw [CuspForm.finrank_map_levelRaiseₗ, finrank_cuspFormCharSpace_one_eleven]
      _ ≤ _ := by
          apply Submodule.finrank_mono
          exact le_iSup_of_le 11 <| le_iSup_of_le 1 <| le_iSup_of_le h₁ <| le_iSup_of_le 1 <|
            le_iSup_of_le (MonoidHom.one_comp _).symm le_rfl

/-- *There is exactly one newform of weight two and trivial nebentypus at level $`11`*: these
newforms are a basis of the new part of $`S_2(11, 1)`, which has dimension $`1`. -/
theorem card_newform_eleven : Nat.card {f : Newform 11 2 // f.χ = 1} = 1 := by
  rw [card_newform_eq_newDimension, newDimension_eleven]

/-! ### Level $`22` -/

/-- $`1 \cdot 11 \mid 22`: the raise $`V_1` takes level $`11` to level $`22`. -/
theorem one_mul_eleven_dvd_twentyTwo : 1 * 11 ∣ 22 := by norm_num

/-- $`2 \cdot 11 \mid 22`: the raise $`V_2` takes level $`11` to level $`22`. -/
theorem two_mul_eleven_dvd_twentyTwo : 2 * 11 ∣ 22 := by norm_num

/-- *$`S_2(22, 1)` has dimension $`2`*: it is $`S_2(\Gamma_0(22))`, of dimension the genus of
$`X_0(22)`. -/
@[simp]
theorem finrank_cuspFormCharSpace_one_twentyTwo :
    finrank ℂ (cuspFormCharSpace 2 (1 : (ZMod 22)ˣ →* ℂˣ)) = 2 := by
  rw [(cuspFormCharSpaceOneEquiv 22 2).finrank_eq,
    Examples.Dimension.finrank_cuspForm_Gamma0_twentyTwo_two]

section TwentyTwo

variable (f : Newform 11 2)

/-- *$`f(z)` has leading term $`q`* at level $`22`, for a newform {lean}`f` of level $`11`. -/
theorem trunc_qExpansion_levelRaise_one_eleven :
    PowerSeries.trunc 2 (qExpansion 1 (CuspForm.levelRaise 1
      (Gamma1_map_le_conjAct_scaleGL_of_dvd one_mul_eleven_dvd_twentyTwo) f.toCuspForm)) =
      Polynomial.X :=
  (f.trunc_qExpansion_levelRaise one_mul_eleven_dvd_twentyTwo).trans (pow_one _)

/-- *$`f(2z)` has leading term $`q^2`* at level $`22`, for a newform {lean}`f` of level $`11`. -/
theorem trunc_qExpansion_levelRaise_two_eleven :
    PowerSeries.trunc 3 (qExpansion 1 (CuspForm.levelRaise 2
      (Gamma1_map_le_conjAct_scaleGL_of_dvd two_mul_eleven_dvd_twentyTwo) f.toCuspForm)) =
      Polynomial.X ^ 2 :=
  f.trunc_qExpansion_levelRaise two_mul_eleven_dvd_twentyTwo

/-- *$`f(z)` and $`f(2z)` are linearly independent* at level $`22`, for a newform {lean}`f` of level
$`11`: level raises of a nonzero cusp form at distinct indices are independent. -/
theorem linearIndependent_levelRaise_eleven :
    LinearIndependent ℂ ![CuspForm.levelRaise 1
      (Gamma1_map_le_conjAct_scaleGL_of_dvd one_mul_eleven_dvd_twentyTwo) f.toCuspForm,
      CuspForm.levelRaise 2
        (Gamma1_map_le_conjAct_scaleGL_of_dvd two_mul_eleven_dvd_twentyTwo) f.toCuspForm] := by
  have hdvd (i : Fin 2) : ![1, 2] i * 11 ∣ 22 := by
    fin_cases i
    exacts [one_mul_eleven_dvd_twentyTwo, two_mul_eleven_dvd_twentyTwo]
  have (i : Fin 2) : NeZero ((![1, 2] : Fin 2 → ℕ) i) := ⟨by fin_cases i <;> simp⟩
  convert CuspForm.linearIndependent_levelRaise (one_mem_strictPeriods_Gamma1_map 11)
    (d := ![1, 2]) (by decide) (fun i ↦ Gamma1_map_le_conjAct_scaleGL_of_dvd (hdvd i))
    f.ne_zero using 1
  ext i : 1
  fin_cases i <;> rfl

end TwentyTwo

/-- *The old part of $`S_2(22, 1)` is spanned by $`f(z)` and $`f(2z)`*, for the newform $`f` of
level $`11` and trivial nebentypus: both are old, they are independent, and the old part lies in
$`S_2(22, 1) \cong S_2(\Gamma_0(22))`, of dimension $`2`. -/
theorem exists_span_levelRaise_eq_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo :
    ∃ f : Newform 11 2, f.χ = 1 ∧ Submodule.span ℂ (Set.range ![CuspForm.levelRaise 1
      (Gamma1_map_le_conjAct_scaleGL_of_dvd one_mul_eleven_dvd_twentyTwo) f.toCuspForm,
      CuspForm.levelRaise 2
        (Gamma1_map_le_conjAct_scaleGL_of_dvd two_mul_eleven_dvd_twentyTwo) f.toCuspForm]) =
      cuspFormsOld 22 2 ⊓ cuspFormCharSpace 2 (1 : (ZMod 22)ˣ →* ℂˣ) := by
  obtain ⟨⟨f, hf⟩⟩ : Nonempty {f : Newform 11 2 // f.χ = 1} :=
    (Nat.card_pos_iff.1 (card_newform_eleven ▸ one_pos)).1
  have h11 : 11 ∣ 22 := by norm_num
  have hχ : (1 : (ZMod 22)ˣ →* ℂˣ) = f.χ.comp (ZMod.unitsMap h11) := by
    rw [hf, MonoidHom.one_comp]
  refine ⟨f, hf, Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)) ?_⟩
  · fin_cases i
    · exact levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace one_mul_eleven_dvd_twentyTwo
        (by norm_num) hχ f.mem_charSpace
    · exact levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace two_mul_eleven_dvd_twentyTwo
        (by norm_num) hχ f.mem_charSpace
  · rw [finrank_span_eq_card (linearIndependent_levelRaise_eleven f), Fintype.card_fin]
    calc _ ≤ finrank ℂ (cuspFormCharSpace 2 (1 : (ZMod 22)ˣ →* ℂˣ)) :=
          Submodule.finrank_mono inf_le_right
      _ = 2 := finrank_cuspFormCharSpace_one_twentyTwo

/-- *The old part of $`S_2(22, 1)` has dimension $`2`*: it is spanned by the independent forms
$`f(z)` and $`f(2z)`. -/
theorem finrank_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo :
    finrank ℂ ↥(cuspFormsOld 22 2 ⊓ cuspFormCharSpace 2 (1 : (ZMod 22)ˣ →* ℂˣ)) = 2 := by
  obtain ⟨f, -, hspan⟩ := exists_span_levelRaise_eq_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo
  rw [← hspan]
  exact (finrank_span_eq_card (linearIndependent_levelRaise_eleven f)).trans (Fintype.card_fin _)

/-- *The new part of $`S_2(22, 1)` is zero*: its old part already has the dimension $`2` of
$`S_2(22, 1) \cong S_2(\Gamma_0(22))`. -/
@[simp]
theorem newDimension_twentyTwo : newDimension 22 = 0 := by
  have h := finrank_cuspFormCharSpace_eq_add 2 (1 : (ZMod 22)ˣ →* ℂˣ)
  rw [finrank_cuspFormCharSpace_one_twentyTwo,
    finrank_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo] at h
  rw [newDimension_def]
  omega

/-! ### Level $`27` -/


private theorem finrank_cuspForm_three_pow_of_signature {e g : ℕ}
    (hg : 12 * g +
      3 * Fintype.card {x : ZMod (3 ^ (e + 1)) // x ^ 2 + 1 = 0} +
      4 * Fintype.card {x : ZMod (3 ^ (e + 1)) // x ^ 2 - x + 1 = 0} +
      6 * ∑ d ∈ (3 ^ (e + 1)).divisors, Nat.totient (d.gcd (3 ^ (e + 1) / d)) =
        12 + 3 ^ e * 4) :
    finrank ℂ (CuspForm (Gamma0 (3 ^ (e + 1))) 2) = g := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two]
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add (3 ^ (e + 1))
  rw [Gamma0_prime_power_index 3 Nat.prime_three (e + 1) (Nat.succ_pos _), Nat.add_sub_cancel,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  omega

/-- The unique weight-two newform of trivial character at level $`27` is counted by the
newspace dimension formula. The levels $`3` and $`9` have genus zero and $`27` has genus one. -/
theorem card_newform_twentySeven : Nat.card {f : Newform 27 2 // f.χ = 1} = 1 := by
  have h₃ : finrank ℂ (CuspForm (Gamma0 3) 2) = 0 :=
    finrank_cuspForm_three_pow_of_signature (e := 0) (by decide)
  have h₉ : finrank ℂ (CuspForm (Gamma0 9) 2) = 0 :=
    finrank_cuspForm_three_pow_of_signature (e := 1) (by decide)
  have h₂₇ : finrank ℂ (CuspForm (Gamma0 27) 2) = 1 :=
    finrank_cuspForm_three_pow_of_signature (e := 2) (by decide)
  rw [card_newform_eq_newDimension, newDimension_def]
  apply Nat.cast_injective (R := ℤ)
  have h := natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_prime_pow_add_two
    Nat.prime_three 1 2
  refine h.trans ?_
  -- Match the three genus calculations above. The powers reduce to numerals, and the
  -- subgroup coercion in those calculations unfolds to the explicit map along `mapGL ℝ`.
  change (finrank ℂ (CuspForm (Gamma0 27) 2) : ℤ) -
    2 * finrank ℂ (CuspForm (Gamma0 9) 2) + finrank ℂ (CuspForm (Gamma0 3) 2) = _
  norm_num [h₃, h₉, h₂₇]

end TauCeti.Examples.Nebentypus
