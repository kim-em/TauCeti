/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bounds
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Bounds
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Bounds
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The sharp non-cuspidal abscissa of convergence

Let $`\Gamma` be a subgroup of $`\operatorname{GL}_2(\mathbb{R})` containing the image of
$`\Gamma_1(N)`, such as $`\Gamma_1(N)` or $`\Gamma_0(N)`. For every modular form of weight $`k` on
$`\Gamma`, the L-series $`\sum a_n n^{-s}` of its period-$`1` $`q`-expansion coefficients
($`\operatorname{qExpansion}(1, f)`) converges absolutely for $`\operatorname{Re} s > k`
(Diamond–Shurman, Proposition 5.9.1). This sharpens the bound $`k + 1` that $`a_n = O(n^k)` gives
for every arithmetic subgroup ({name}`ModularForm.abscissaOfAbsConv_qExpansion_coeff_le`).

A form on $`\Gamma` restricts to a form on $`\Gamma_1(N)` with the same period-$`1` $`q`-expansion
($`\operatorname{qExpansion}(1, f)`), and $`\Gamma_1(N)` has strict cusp width $`1` at $`\infty`. On
$`\Gamma_1(N)` the proof splits by weight:

* In weight $`k \le 0` every positive $`q`-expansion coefficient vanishes
  ({name}`ModularForm.abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos`), so the abscissa
  is {lean}`(⊥ : EReal)`.
* In weight $`k \ge 3` the form splits into its Eisenstein and cuspidal parts (Diamond–Shurman,
  Theorem 4.5.2; {name}`TauCeti.EisensteinSeries.span_range_form_eq_congruenceEisensteinSubspace`).
  The normalized raised Eisenstein series with character have twisted divisor-sum coefficients
  $`O(n^{k-1})` ({name}`TauCeti.EisensteinSeries.CharIndex.isBigO_qExpansion_form_coeff`), and the
  cuspidal part obeys Hecke's bound $`O(n^{k/2})`, giving $`a_n = O(n^{k-1})`.
* In weight two the Eisenstein part is spanned by the series $`E_2^{\psi,\varphi,t}` and
  $`E_2(z) - t E_2(tz)` (Diamond–Shurman, Theorem 4.6.2;
  {name}`TauCeti.EisensteinSeries.span_range_weightTwoForm_eq_congruenceG2Subspace`), whose
  coefficients are bounded by $`\sigma_1(n)` and hence are $`O(n^{1+\varepsilon})` for every
  $`\varepsilon > 0`
  ({name}`TauCeti.EisensteinSeries.isBigO_qExpansion_coeff_of_mem_span_weightTwoForm`).
* In weight one the form splits into the span of the weight-one Eisenstein series
  $`E_1^{\psi,\varphi,t}` and the cusp-form submodule (Diamond–Shurman, Theorem 4.8.1;
  {name}`TauCeti.EisensteinSeries.isCompl_span_range_weightOneForm_cuspFormSubmodule`). On the
  Eisenstein span the coefficients are bounded by $`\sigma_0(n) = O(n^{\varepsilon})`, giving
  abscissa at most $`1`
  ({name}`TauCeti.EisensteinSeries.abscissaOfAbsConv_qExpansion_coeff_le_of_mem_span_weightOneForm`);
  on the cuspidal part Hecke's pointwise estimate $`O(n^{1/2})` would only give $`3/2`, whereas the
  mean-square bound $`\sum_{n \le X} |a_n|^2 = O(X)` and Cauchy–Schwarz give abscissa at most
  $`(1 + 1)/2 = 1` ({name}`CuspForm.abscissaOfAbsConv_qExpansion_coeff_le`).

In weights one and two the estimate $`a_n = O(n^{k-1})` is false (the divisor sum $`\sigma_1(n)` is
not $`O(n)`), so the hypothesis $`3 \le k` cannot be dropped from that coefficient bound.

## Main results

* {forward}`TauCeti.isBigO_qExpansion_coeff_of_mem_cuspFormSubmodule`: cusp forms on $`\Gamma_1(N)`
  of weight $`m \ge 2` have period-$`1` $`q`-expansion coefficients $`O(n^{m-1})`.
* {forward}`TauCeti.ModularFormClass.qExpansion_isBigO_of_Gamma1_le`: the period-$`1` coefficient
  bound $`a_n = O(n^{k-1})` in weight $`k \ge 3`.
* {forward}`TauCeti.ModularFormClass.qExpansion_isBigO_rpow_of_Gamma1_le`: the period-$`1`
  coefficient bound $`a_n = O(n^{k-1+\varepsilon})` for every $`\varepsilon > 0`, in weight
  $`k \ge 2`.
* {forward}`TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le`: in every
  weight $`k`, the abscissa of absolute convergence of the period-$`1` $`q`-expansion coefficient
  L-series ($`\operatorname{qExpansion}(1, f)`) is at most $`k`, giving absolute convergence on
  $`\operatorname{Re} s > k`
  ({forward}`TauCeti.ModularFormClass.LSeriesSummable_qExpansion_coeff_of_Gamma1_le`).

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Theorems 4.5.2, 4.6.2, and 4.8.1,
  and Proposition 5.9.1.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Filter Asymptotics
open TauCeti.EisensteinSeries
open scoped MatrixGroups

namespace TauCeti

variable {N m : ℕ} [NeZero N]

/-- *Coefficient bound for cusp forms of weight at least two*: a modular form of weight $`m \ge 2`
on $`\Gamma_1(N)` lying in the cusp-form submodule has $`q`-expansion coefficients $`O(n^{m-1})`.
This follows from Hecke's bound $`O(n^{m/2})` ({name}`CuspFormClass.qExpansion_isBigO`) and, unlike
{forward}`ModularFormClass.qExpansion_isBigO_of_Gamma1_le`, already holds in weight two. -/
theorem isBigO_qExpansion_coeff_of_mem_cuspFormSubmodule (hm : 2 ≤ m)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) m}
    (hf : f ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) m) :
    (fun n ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (m - 1) := by
  obtain ⟨c, rfl⟩ := hf
  have hc := CuspFormClass.qExpansion_isBigO c
  rw [strictWidthInfty_Gamma1] at hc
  refine hc.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := mod_cast hn
  have hexp : ((m : ℤ) : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (2 : ℝ) ≤ m := mod_cast hm
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hn' hexp

/-- In weight $`m \ge 3`, every modular form on $`\Gamma_1(N)` has $`q`-expansion coefficients
$`O(n^{m-1})`: its Eisenstein part is a combination of the normalized raised series with
character, and its cuspidal part obeys Hecke's bound. -/
private lemma isBigO_qExpansion_coeff_Gamma1 (hm : 3 ≤ (m : ℤ))
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) m) :
    (fun n ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (m - 1) := by
  let Q := ModularForm.qExpansionLinearMap one_pos (one_mem_strictPeriods_Gamma1_map N) (m : ℤ)
  have hQ (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) m) : Q g = qExpansion 1 g :=
    ModularForm.qExpansionLinearMap_apply _ _ g
  have hf : f ∈ congruenceEisensteinSubspace (Gamma_le_Gamma1 N) hm ⊔
      ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) m := by
    rw [sup_congruenceEisensteinSubspace_cuspFormSubmodule_eq_top]
    exact Submodule.mem_top
  obtain ⟨e, he, c, hc, rfl⟩ := Submodule.mem_sup.mp hf
  clear hf
  rw [← span_range_form_eq_congruenceEisensteinSubspace hm] at he
  have hE : (fun n ↦ (Q e).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (m - 1) := by
    induction he using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨a, rfl⟩ := hg
        simpa only [hQ] using a.isBigO_qExpansion_form_coeff hm
    | zero => simpa using isBigO_zero (fun n : ℕ ↦ (n : ℝ) ^ (m - 1)) atTop
    | add g h _ _ hg hh => simpa using hg.add hh
    | smul a g _ hg => simpa using hg.const_mul_left a
  have hC := isBigO_qExpansion_coeff_of_mem_cuspFormSubmodule (by omega) hc
  rw [← hQ] at hC ⊢
  simpa using hE.add hC

/-- In weight two, every modular form on $`\Gamma_1(N)` has $`q`-expansion coefficients
$`O(n^{1+\varepsilon})` for every $`\varepsilon > 0`: its Eisenstein part is a combination of the
series $`E_2^{\psi,\varphi,t}` and $`E_2(z) - t E_2(tz)`, and its cuspidal part obeys Hecke's bound.
-/
private lemma isBigO_qExpansion_coeff_Gamma1_two {ε : ℝ} (hε : 0 < ε)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    (fun n ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + ε) := by
  let Q := ModularForm.qExpansionLinearMap one_pos (one_mem_strictPeriods_Gamma1_map N) 2
  have hQ (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2) : Q g = qExpansion 1 g :=
    ModularForm.qExpansionLinearMap_apply _ _ g
  have hf : f ∈ Submodule.span ℂ (Set.range (CharIndex.weightTwoForm (N := N))) ⊔
      ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) 2 := by
    rw [span_range_weightTwoForm_eq_congruenceG2Subspace,
      (isCompl_congruenceG2Subspace_cuspFormSubmodule (Gamma_le_Gamma1 N)).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨e, he, c, hc, rfl⟩ := Submodule.mem_sup.mp hf
  clear hf
  have hE := isBigO_qExpansion_coeff_of_mem_span_weightTwoForm hε he
  -- Hecke's bound `O(n)` for the cuspidal part is weaker than `O(n^(1+ε))`
  have hC : (fun n ↦ (qExpansion 1 c).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + ε) := by
    refine (isBigO_qExpansion_coeff_of_mem_cuspFormSubmodule (m := 2) le_rfl hc).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith)
  rw [← hQ] at hE hC ⊢
  simpa using hE.add hC

/-- In weight one, every modular form on $`\Gamma_1(N)` has coefficient L-series abscissa at most
$`1`: its Eisenstein part lies in the span of the series $`E_1^{\psi,\varphi,t}` (abscissa at most
$`1` from $`\sigma_0(n) = O(n^{\varepsilon})`), and its cuspidal part has abscissa at most
$`(1 + 1) / 2 = 1` by the mean-square estimate and Cauchy–Schwarz. -/
private lemma abscissaOfAbsConv_qExpansion_coeff_Gamma1_one
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) :
    LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f).coeff n) ≤ (1 : EReal) := by
  let Q := ModularForm.qExpansionLinearMap one_pos (one_mem_strictPeriods_Gamma1_map N) 1
  have hQ (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) : Q g = qExpansion 1 g :=
    ModularForm.qExpansionLinearMap_apply _ _ g
  have hf : f ∈ Submodule.span ℂ (Set.range (CharIndex.weightOneForm (N := N))) ⊔
      _root_.ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) 1 := by
    rw [(isCompl_span_range_weightOneForm_cuspFormSubmodule (N := N)).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨e, he, c, hc, rfl⟩ := Submodule.mem_sup.mp hf
  have hE : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 e).coeff n) ≤ 1 :=
    abscissaOfAbsConv_qExpansion_coeff_le_of_mem_span_weightOneForm he
  have hC : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 c).coeff n) ≤ 1 := by
    obtain ⟨c₀, rfl⟩ := hc
    have hc₀ := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le c₀
    rw [strictWidthInfty_Gamma1] at hc₀
    have hcoe : (⇑(CuspForm.toModularFormₗ c₀) : ℍ → ℂ) = ⇑c₀ :=
      funext (CuspForm.toModularFormₗ_apply c₀)
    have h1 : ((((1 : ℤ) : ℝ) + 1) / 2 : ℝ) = 1 := by norm_num
    simpa only [hcoe, h1, EReal.coe_one] using hc₀
  have hadd : (fun n ↦ (qExpansion 1 ⇑(e + c)).coeff n) =
      (fun n ↦ (qExpansion 1 e).coeff n) + (fun n ↦ (qExpansion 1 c).coeff n) := by
    ext n
    rw [← hQ (e + c), map_add, hQ e, hQ c, map_add, Pi.add_apply]
  rw [hadd]
  exact (LSeries.abscissaOfAbsConv_add_le _ _).trans (max_le hE hC)

namespace ModularFormClass

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]

/-- *Coefficient bound for modular forms of weight at least three*: if {lean}`Γ` contains
$`\Gamma_1(N)`, then a modular form of weight $`k \ge 3` on {lean}`Γ` has $`q`-expansion
coefficients $`O(n^{k-1})`. This sharpens Mathlib's {name}`ModularFormClass.qExpansion_isBigO`,
which gives $`O(n^k)` for every arithmetic subgroup. -/
theorem qExpansion_isBigO_of_Gamma1_le (hΓ : (Gamma1 N).map (mapGL ℝ) ≤ Γ) (hk : 3 ≤ k)
    [ModularFormClass F Γ k] (f : F) :
    (fun n ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (k - 1) := by
  lift k to ℕ using (by omega)
  have h := isBigO_qExpansion_coeff_Gamma1 hk
    (_root_.ModularForm.restrict hΓ (ModularFormClass.modularForm f))
  have hexp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hcoe : ⇑(_root_.ModularForm.restrict hΓ (ModularFormClass.modularForm f)) = ⇑f := by
    ext; simp
  simpa only [hcoe, hexp, zpow_natCast] using h

/-- *Coefficient bound for modular forms of weight at least two*: if {lean}`Γ` contains
$`\Gamma_1(N)`, then for every $`\varepsilon > 0` a modular form of weight $`k \ge 2` on {lean}`Γ`
has $`q`-expansion coefficients $`O(n^{k-1+\varepsilon})`. In weight $`k \ge 3` this follows from
the sharper {name}`qExpansion_isBigO_of_Gamma1_le`; in weight two the factor $`n^{\varepsilon}`
absorbs the divisor sums $`\sigma_1(n)` of the Eisenstein series. -/
theorem qExpansion_isBigO_rpow_of_Gamma1_le (hΓ : (Gamma1 N).map (mapGL ℝ) ≤ Γ) (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) [ModularFormClass F Γ k] (f : F) :
    (fun n ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) - 1 + ε) := by
  have hcases : k = 2 ∨ 3 ≤ k := by omega
  obtain rfl | hk3 := hcases
  · have h := isBigO_qExpansion_coeff_Gamma1_two hε
      (_root_.ModularForm.restrict hΓ (ModularFormClass.modularForm f))
    have hcoe : ⇑(_root_.ModularForm.restrict hΓ (ModularFormClass.modularForm f)) = ⇑f := by
      ext; simp
    have hexp : ((2 : ℤ) : ℝ) - 1 + ε = 1 + ε := by norm_num
    simpa only [hcoe, hexp] using h
  · refine (qExpansion_isBigO_of_Gamma1_le hΓ hk3 f).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      ← Real.rpow_intCast, Int.cast_sub, Int.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)

/-- *The sharp non-cuspidal abscissa* (Diamond–Shurman, Proposition 5.9.1): if {lean}`Γ` contains
$`\Gamma_1(N)`, then for every modular form of weight {lean}`k` on {lean}`Γ` the L-series of its
period-$`1` $`q`-expansion coefficients ({lean}`qExpansion 1 f`) has abscissa of absolute
convergence at most {lean}`k` (in nonpositive weight $`k \le 0`, the abscissa is
{lean}`(⊥ : EReal)`). -/
theorem abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le
    (hΓ : (Gamma1 N).map (mapGL ℝ) ≤ Γ) [ModularFormClass F Γ k] (f : F) :
    LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f).coeff n) ≤ ((k : ℝ) : EReal) := by
  have hcases : k ≤ 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  rcases hcases with hk0 | rfl | hk2
  · let f₁ := _root_.ModularForm.restrict hΓ (ModularFormClass.modularForm f)
    have hcoe : ⇑f₁ = ⇑f := by ext; simp [f₁]
    rw [← hcoe, _root_.ModularForm.abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos hk0
      f₁]
    exact bot_le
  · let f₁ := _root_.ModularForm.restrict hΓ (ModularFormClass.modularForm f)
    have hcoe : ⇑f₁ = ⇑f := by ext; simp [f₁]
    rw [← hcoe]
    simpa only [Int.cast_one, EReal.coe_one] using abscissaOfAbsConv_qExpansion_coeff_Gamma1_one f₁
  · refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    have hε : 0 < (y - k) / 2 := by linarith
    refine LSeriesSummable_of_isBigO_rpow (x := k + (y - k) / 2)
      (by simp only [Complex.ofReal_re]; linarith) ?_
    have hexp : (k : ℝ) + (y - k) / 2 - 1 = k - 1 + (y - k) / 2 := by ring
    simpa only [hexp] using qExpansion_isBigO_rpow_of_Gamma1_le hΓ hk2 hε f

/-- If {lean}`Γ` contains $`\Gamma_1(N)`, the L-series of the period-$`1` $`q`-expansion
coefficients ({lean}`qExpansion 1 f`) of a modular form of weight {lean}`k` on {lean}`Γ` converges
absolutely on the half-plane $`\operatorname{Re} s > k`. -/
theorem LSeriesSummable_qExpansion_coeff_of_Gamma1_le
    (hΓ : (Gamma1 N).map (mapGL ℝ) ≤ Γ) [ModularFormClass F Γ k] (f : F) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ (qExpansion 1 f).coeff n) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le hΓ f).trans_lt (mod_cast hs))

end ModularFormClass

end TauCeti
