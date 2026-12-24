/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.Complex.AppellHumbert.Isogeny
import scripts.DocRoles

set_option doc.verso true

/-!
# Isogeny pullback of CM theta sections

For a lattice $`\Lambda` ({name}`PeriodPair`) with a CM point $`t` for $`d \equiv 7 \pmod 8`
({name}`PeriodPair.IsCMPoint`), the translated theta function
$`\theta = \operatorname{translatedTheta}(L, t)` lies in the theta space of the Appell–Humbert datum
$`D_{\theta} = D + \operatorname{ofAddChar}(\operatorname{riemannChar}(D, t))`, where
$`D = \operatorname{sigmaSignData}(\Lambda)`.

This file computes the semicharacter of $`D_{\theta}` on $`\Lambda` and proves that pulling back a
degree-$`k` theta section along an isogeny $`z \mapsto a z` of degree $`N` from $`\Lambda` to
$`\Lambda'` ({name}`ZLattice.IsIsogeny`: $`a \Lambda \subseteq \Lambda'` and
$`\|a\|^2 \operatorname{area}(\Lambda) = N \operatorname{area}(\Lambda')`) produces a
degree-$`(k \cdot N)` theta section for $`D_{\theta}`:

* {forward}`PeriodPair.IsCMPoint.semichar_translatedTheta_cmOmega_mul`: for $`d \equiv 7 \pmod 8`
  and $`a \in \{\omega, \operatorname{conj}(\omega)\}`, the semicharacter of $`D_{\theta}` equals
  $`1` on $`a \cdot l` for every $`l \in \Lambda`.
* {forward}`PeriodPair.IsCMPoint.exists_int_semichar_translatedTheta_eq_neg_one_zpow`: for
  $`d \equiv 7 \pmod 8` and $`l \in \Lambda`,
  $`n = \|l\|^2 \sqrt{d} / (2 \operatorname{area}(\Lambda))` is an integer and
  $`\chi_{\theta}(l) = (-1)^n`.
* {forward}`PeriodPair.IsCMPoint.semichar_translatedTheta_eq_circleExp`: for $`d \equiv 7 \pmod 8`
  and $`l \in \Lambda`, $`\chi_{\theta}(l) = \exp(\pi i E(l, \operatorname{conj}(\omega) l))`, the
  canonical semicharacter for multiplication by $`\operatorname{conj}(\omega)`.
* {forward}`PeriodPair.IsCMPoint.semichar_translatedTheta_mul_of_isIsogeny`: under a CM isogeny of
  degree $`N`, $`\chi'_{\theta'}(a \cdot l) = \chi_{\theta}(l)^N`.
* {forward}`PeriodPair.IsCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny`: pulling back a section in
  the theta space of $`k \cdot D'_{\theta'}` along $`z \mapsto a \cdot z` yields a section in
  the theta space of $`(k \cdot N) \cdot D_{\theta}`.
* {forward}`PeriodPair.IsCMPoint.comp_mul_twistedTranslate_mem_thetaSpace_of_isIsogeny`: pulling
  back $`T_v g` for a degree-$`1` section $`g` along a CM self-isogeny
  $`z \mapsto \operatorname{conj}(\delta) \cdot z` of degree $`N` with $`\delta \cdot v \in \Lambda`
  yields a section in the theta space of $`N \cdot D_{\theta}`.

## Provenance

Adapted from the source's lemmas [multiplier\_quadGen\_mul][ThetaSections-444],
[multiplier\_eq\_canonicalMultiplier][ThetaSections-488],
[exists\_int\_twistedTranslate\_theta\_eq\_neg\_one\_zpow][ThetaSections-511],
[multiplier\_mul\_of\_isIsogeny][ThetaSections-531],
[comp\_mul\_mem\_sections][ThetaSections-553], and
[twistedTranslate\_comp\_mem][ThetaSections-825] in
[grh/src/Lib/CM/Sigma/ThetaSections.lean][ThetaSections] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from the source's CM lattices for $`d` to {name}`PeriodPair` and
{name}`PeriodPair.IsCMPoint`. The general pullback of twisted translations
(the source's lemma [twistedTranslate\_comp\_isogeny][ThetaSections-428]) is
{name}`ZLattice.twistedTranslate_nsmul_appellHumbertData_comp_mul_of_covolume_eq`.

[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
[ThetaSections-444]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L444
[ThetaSections-488]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L488
[ThetaSections-511]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L511
[ThetaSections-531]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L531
[ThetaSections-553]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L553
[ThetaSections-825]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L825
[ThetaSections-428]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L428
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace PeriodPair

namespace IsCMPoint

variable {L L' : PeriodPair} {d : ℕ} {t t' : ℂ}

/-- For $`d \equiv 7 \pmod 8` and $`a \in \{\omega, \operatorname{conj}(\omega)\}`, the
translated-theta semicharacter equals $`1` at $`a \cdot l` for every $`l \in \Lambda`. -/
theorem semichar_translatedTheta_cmOmega_mul (h : L.IsCMPoint d t) (hd : d % 8 = 7) {a l : ℂ}
    (ha : a = cmOmega d ∨ a = conj (cmOmega d)) (hl : l ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar
        ⟨a * l, h.mul_mem ha hl⟩ =
      1 := by
  have hnotMem : (2 * t + a * l) / 2 ∉ L.lattice := fun hx ↦ by
    have hkill := L.mul_one_sub_mul_mem hd ha (by rwa [mul_div_cancel₀ l two_ne_zero])
    have h1a : (1 - a) * t ∈ L.lattice := by
      convert sub_mem (sub_mem hx (h.mul_mem ha hx)) hkill using 1
      ring
    exact h.mul_notMem (one_sub_eq_cmOmega_or_eq_conj ha) h1a
  rw [ZLattice.semichar_sigmaSignData_add_ofAddChar_riemannChar h.two_mul_mem,
    ZLattice.sigmaSign_of_div_two_notMem (by simpa using h.notMem),
    ZLattice.sigmaSign_of_div_two_notMem hnotMem, neg_mul_neg, one_mul]

/-- For $`d \equiv 7 \pmod 8` and $`l \in \Lambda`, the translated-theta semicharacter is the
canonical semicharacter $`\exp(\pi i E(l, \operatorname{conj}(\omega) l))` for multiplication by
$`\operatorname{conj}(\omega)`. -/
theorem semichar_translatedTheta_eq_circleExp (h : L.IsCMPoint d t) (hd : d % 8 = 7)
    (l : L.lattice) :
    (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar l =
      Circle.exp (π * (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).riemannForm
          l (conj (cmOmega d) * (l : ℂ))) := by
  set Dθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  set l₁ : L.lattice := ⟨cmOmega d * l, h.cmOmega_mul_mem l.property⟩
  set l₂ : L.lattice := ⟨conj (cmOmega d) * l, h.conj_cmOmega_mul_mem l.property⟩
  have hsum : l₁ + l₂ = l := Subtype.ext <| by
    simp only [Submodule.coe_add, l₁, l₂]
    linear_combination (l : ℂ) * cmOmega_add_conj (d := d)
  have hE : Dθ.riemannForm l₁ l₂ = Dθ.riemannForm l l₂ := by
    rw [← hsum, Submodule.coe_add, Dθ.riemannForm.map_add, LinearMap.add_apply, Dθ.riemannForm_self,
      add_zero]
  have hcoc := Dθ.semichar_add_eq_circleExp_mul l₁ l₂
  rw [hsum, hE, h.semichar_translatedTheta_cmOmega_mul hd (.inl rfl) l.property,
    h.semichar_translatedTheta_cmOmega_mul hd (.inr rfl) l.property, mul_one, mul_one] at hcoc
  exact hcoc

/-- For $`d \equiv 7 \pmod 8` and $`l \in \Lambda`,
$`n = \|l\|^2 \cdot \sqrt{d} / (2 \cdot \operatorname{covolume}(L))` is an integer and the
translated-theta semicharacter satisfies $`\chi_{\theta}(l) = (-1)^n`. -/
theorem exists_int_semichar_translatedTheta_eq_neg_one_zpow (h : L.IsCMPoint d t)
    (hd : d % 8 = 7) (l : L.lattice) :
    ∃ n : ℤ, (n : ℝ) = ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) / (2 * ZLattice.covolume L.lattice) ∧
      (((ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar l :
          Circle) : ℂ) = (-1 : ℂ) ^ n := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + AppellHumbertData.ofAddChar (D.riemannChar t)
  set l₂ : L.lattice := ⟨conj (cmOmega d) * l, h.conj_cmOmega_mul_mem l.property⟩
  obtain ⟨n, hn⟩ := D.exists_riemannForm_eq_intCast l l₂
  have hEeq : Dθ.riemannForm l l₂ = D.riemannForm l l₂ := by
    rw [AppellHumbertData.riemannForm_eq_form_riemannForm, AppellHumbertData.form_add_ofAddChar,
      ← AppellHumbertData.riemannForm_eq_form_riemannForm]
  have hval : (n : ℝ) = ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) / (2 * ZLattice.covolume L.lattice) := by
    rw [← hn, ZLattice.riemannForm_sigmaSignData_apply]
    simp only [l₂, map_mul, conj_conj]
    rw [← mul_assoc, mul_right_comm (l : ℂ), Complex.mul_conj', ← Complex.ofReal_pow, mul_comm,
      Complex.im_mul_ofReal, im_cmOmega]
    ring
  refine ⟨n, hval, ?_⟩
  rw [h.semichar_translatedTheta_eq_circleExp hd l, hEeq, hn, mul_comm π, Circle.exp_intCast_mul,
    Circle.coe_zpow, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Under a CM isogeny $`a : \mathbb{C}` of degree {lean}`N` between two CM points for
$`d \equiv 7 \pmod 8`, the translated-theta semicharacters satisfy
$`\chi'_{\theta'}(a \cdot l) = \chi_{\theta}(l)^N`. -/
theorem semichar_translatedTheta_mul_of_isIsogeny (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hd : d % 8 = 7) {a : ℂ} {N : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L'.lattice a N)
    (l : L.lattice) :
    (ZLattice.sigmaSignData L'.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L'.lattice).riemannChar t')).semichar
        ⟨a * l, hiso.mul_mem l.property⟩ =
      ((ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar
          l) ^ N := by
  obtain ⟨n, hn, hχ⟩ := h.exists_int_semichar_translatedTheta_eq_neg_one_zpow hd l
  obtain ⟨n', hn', hχ'⟩ :=
    h'.exists_int_semichar_translatedTheta_eq_neg_one_zpow hd ⟨a * l, hiso.mul_mem l.property⟩
  have hA : ZLattice.covolume L.lattice MeasureTheory.volume ≠ 0 :=
    (ZLattice.covolume_pos L.lattice MeasureTheory.volume).ne'
  have hA' : ZLattice.covolume L'.lattice MeasureTheory.volume ≠ 0 :=
    (ZLattice.covolume_pos L'.lattice MeasureTheory.volume).ne'
  have hexp : (n' : ℝ) = n * N := by
    rw [hn, hn']
    simp only [norm_mul, mul_pow]
    field_simp [hA, hA']
    linear_combination ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) * hiso.norm_sq_mul_covolume
  have hneq : n' = n * N := by exact_mod_cast hexp
  apply Subtype.ext
  rw [hχ', Circle.coe_pow, hχ, hneq, zpow_mul, zpow_natCast]

private theorem isAppellHumbertMultiplier_translatedTheta (L : PeriodPair) (t : ℂ) :
    ZLattice.IsAppellHumbertMultiplier L.lattice
      (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar :=
  fun l m _ hn ↦
    (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar_add_eq_neg_one_zpow_mul l m <|
      by simpa only [map_add, AppellHumbertData.riemannForm_ofAddChar, add_zero,
        ZLattice.riemannForm_sigmaSignData_apply, ← ZLattice.im_hermitianForm] using hn

private theorem translatedTheta_data_eq_appellHumbertData (L : PeriodPair) (t : ℂ) :
    ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t) =
      ZLattice.appellHumbertData L.lattice _ (isAppellHumbertMultiplier_translatedTheta L t) := by
  apply AppellHumbertData.ext
  · refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp only [AppellHumbertData.form_add_ofAddChar, ZLattice.sigmaSignData_def,
      ZLattice.form_appellHumbertData_apply]
  · exact (ZLattice.semichar_appellHumbertData _).symm

private theorem semichar_translatedTheta_eq_circleExp_hermitianForm (h : L.IsCMPoint d t)
    (hd : d % 8 = 7) (l : L.lattice) :
    (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar l =
      Circle.exp (π * (ZLattice.hermitianForm L.lattice l (conj (cmOmega d) * (l : ℂ))).im) := by
  simpa only [map_add, AppellHumbertData.riemannForm_ofAddChar, add_zero,
    ZLattice.riemannForm_sigmaSignData_apply, ← ZLattice.im_hermitianForm] using
    h.semichar_translatedTheta_eq_circleExp hd l

/-- Pulling back a degree-{lean}`k` theta section for {lean}`L'` along a CM isogeny
$`z \mapsto a \cdot z` of degree {lean}`N` yields a degree-$`(k \cdot N)` theta section for
{lean}`L`. -/
theorem comp_mul_mem_thetaSpace_of_isIsogeny (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hd : d % 8 = 7) {a : ℂ} {N k : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L'.lattice a N)
    {g : ℂ → ℂ}
    (hg : g ∈ (k • (ZLattice.sigmaSignData L'.lattice +
      AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace) :
    (fun z : ℂ ↦ g (a * z)) ∈
      ((k * N) • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  rw [translatedTheta_data_eq_appellHumbertData L t]
  rw [translatedTheta_data_eq_appellHumbertData L' t'] at hg
  exact hiso.comp_mul_mem_thetaSpace (isAppellHumbertMultiplier_translatedTheta L t)
    (isAppellHumbertMultiplier_translatedTheta L' t')
    (h.semichar_translatedTheta_eq_circleExp_hermitianForm hd)
    (h'.semichar_translatedTheta_eq_circleExp_hermitianForm hd) hg

/-- Pulling back the twisted translate $`T_v g` of a degree-$`1` theta section {lean}`g` along a CM
self-isogeny $`z \mapsto \operatorname{conj}(\delta) \cdot z` of degree {lean}`N` with
{lean}`δ * v ∈ L.lattice` yields a degree-{lean}`N` theta section for {lean}`L`. -/
theorem comp_mul_twistedTranslate_mem_thetaSpace_of_isIsogeny (h : L.IsCMPoint d t)
    (hd : d % 8 = 7) {δ v : ℂ} {N : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N)
    (hv : δ * v ∈ L.lattice) {g : ℂ → ℂ}
    (hg : g ∈ (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t)).thetaSpace) :
    (fun z ↦ (ZLattice.sigmaSignData L.lattice).twistedTranslate v g (conj δ * z)) ∈
      (N • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  rw [← AppellHumbertData.twistedTranslate_add_ofAddChar (D := ZLattice.sigmaSignData L.lattice)
    ((ZLattice.sigmaSignData L.lattice).riemannChar t) v,
    translatedTheta_data_eq_appellHumbertData L t]
  rw [translatedTheta_data_eq_appellHumbertData L t] at hg
  exact hiso.comp_mul_twistedTranslate_mem_thetaSpace
    (isAppellHumbertMultiplier_translatedTheta L t)
    (h.semichar_translatedTheta_eq_circleExp_hermitianForm hd)
    (by simpa only [conj_conj] using hv) hg

end IsCMPoint

end PeriodPair
