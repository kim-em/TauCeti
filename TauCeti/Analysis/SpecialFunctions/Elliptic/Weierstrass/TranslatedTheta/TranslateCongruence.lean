/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted-translate congruences and integer dilations of {name}`PeriodPair.translatedTheta`

For a period pair $`L` ({name}`PeriodPair`) and $`t : \mathbb{C}`, write $`\theta` for
{name}`PeriodPair.translatedTheta` of $`L` at $`t`, $`T_u` for
{name}`TauCeti.AppellHumbertData.twistedTranslate` by $`u` with respect to
{name}`ZLattice.sigmaSignData` of the lattice of $`L`, and
$`D_\theta := \operatorname{sigmaSignData}(\operatorname{lattice}(L)) +` the image under
{name}`TauCeti.AppellHumbertData.ofAddChar` of the {name}`TauCeti.AppellHumbertData.riemannChar` of
that data at $`t`. This file establishes the zero-value, congruence-invariance, and integer-dilation
properties of $`T_u \theta` used in complex multiplication for translates of $`\theta` (the
half-period hypothesis {forward_lean (ns := PeriodPair)}`2 * (t : ℂ) ∈ (L : PeriodPair).lattice` is
assumed only where the individual results state it):

* {forward}`PeriodPair.twistedTranslate_translatedTheta_add_self_apply_zero`: if
  {forward_lean (ns := PeriodPair)}`(t : ℂ) ∉ (L : PeriodPair).lattice`,
  {forward_lean (ns := PeriodPair)}`2 * (t : ℂ) ∈ (L : PeriodPair).lattice`, and $`\theta u = 0`,
  then $`(T_{u + u} \theta) 0 = -1`.
* {forward}`PeriodPair.twistedTranslate_translatedTheta_add_two_mul`: if
  {forward_lean (ns := PeriodPair)}`2 * (t : ℂ) ∈ (L : PeriodPair).lattice`,
  {forward_lean (ns := PeriodPair)}`((N : ℕ) : ℂ) * u ∈ (L : PeriodPair).lattice`, and
  {forward_lean (ns := PeriodPair)}`(l : ℂ) ∈ (L : PeriodPair).lattice`, then
  $`T_{u + 2 \cdot N \cdot l} \theta = T_u \theta`.
* {forward}`PeriodPair.twistedTranslate_translatedTheta_eq_of_sub_eq_two_mul`: invariance
  $`T_{u'} \theta = T_u \theta` whenever
  {forward_lean (ns := PeriodPair)}`2 * (t : ℂ) ∈ (L : PeriodPair).lattice`,
  {forward_lean (ns := PeriodPair)}`((N : ℕ) : ℂ) * u ∈ (L : PeriodPair).lattice`,
  {forward_lean (ns := PeriodPair)}`(l : ℂ) ∈ (L : PeriodPair).lattice`, and
  $`u' - u = 2 \cdot N \cdot l`.
* {forward}`PeriodPair.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace`: if
  {forward_lean (ns := PeriodPair)}`2 * (t : ℂ) ∈ (L : PeriodPair).lattice` and
  {forward_lean (ns := PeriodPair)}`((n : ℤ) : ℂ) * u ∈ (L : PeriodPair).lattice`
  ($`n : \mathbb{Z}`), then $`z \mapsto (T_u \theta)(n z)` lies in
  $`\operatorname{thetaSpace}(|n|^2 \cdot D_\theta)`.
* {forward}`PeriodPair.twistedTranslate_translatedTheta_apply_eq_zero_iff`: for
  {forward_lean (ns := PeriodPair)}`(t : ℂ) ∉ (L : PeriodPair).lattice`,
  $`(T_u \theta)(w) = 0 \iff w + u + t \in \operatorname{lattice}(L)`.

## Provenance

Adapted from the source's lemma on the value at zero of the twisted translate by a doubled zero,
the source's lemma on shifting the twisted translate of theta by twice a lattice multiple,
the source's invariance lemma for twisted translates of theta under integral differences, and
[`New.CMLattice.twistedTranslate_theta_comp_intCast_mul_mem`][ConjugateCurve-587] in
[grh/src/Lib/CM/ConjugateCurve.lean][ConjugateCurve] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC); the substantive congruence and integer-dilation proofs are generalized to
{name}`TauCeti.AppellHumbertData` in {module}`TauCeti.Analysis.Complex.AppellHumbert.Translation`
and specialized to {name}`PeriodPair` here.

[ConjugateCurve]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/ConjugateCurve.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ConjugateCurve-587]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/ConjugateCurve.lean#L587
-/

public section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace PeriodPair

/-- If {lean}`t ∉ L.lattice`, {lean}`2 * t ∈ L.lattice`, and {lean}`L.translatedTheta t u = 0`, then
the twisted translate of {lean}`L.translatedTheta t` by $`u + u` takes the value $`-1` at $`0`. -/
theorem twistedTranslate_translatedTheta_add_self_apply_zero (L : PeriodPair) {t u : ℂ}
    (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (hu : L.translatedTheta t u = 0) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate (u + u) (L.translatedTheta t) 0 = -1 := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + AppellHumbertData.ofAddChar (D.riemannChar t)
  have hadd : u + t ∈ L.lattice := (L.translatedTheta_eq_zero_iff ht).mp hu
  have h2u : u + u ∈ L.lattice := by
    convert sub_mem (add_mem hadd hadd) h2t using 1
    ring
  set l : L.lattice := ⟨u + u, h2u⟩
  have hlaw := AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) l
  have h0 : D.twistedTranslate (u + u) (L.translatedTheta t) 0 = (Dθ.semichar l : ℂ) := by
    have htw := congrFun (LinearMap.congr_fun
      (D.twistedTranslate_add_ofAddChar (D.riemannChar t) (l : ℂ)).symm (L.translatedTheta t)) 0
    have hl0 := congrFun hlaw 0
    simpa only [l, Pi.smul_apply, smul_eq_mul, L.translatedTheta_zero ht, mul_one] using
      htw.trans hl0
  have hsig : D.semichar l = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    refine ZLattice.sigmaSign_of_div_two_notMem fun hm ↦ ht ?_
    have hsub : t = (u + t) - (u + u) / 2 := by ring
    exact hsub ▸ sub_mem hadd (by simpa [l] using hm)
  have hrc : D.riemannChar t l = 1 := by
    have hl : l = (2 : ℤ) • (⟨u + t, hadd⟩ : L.lattice) - ⟨2 * t, h2t⟩ :=
      Subtype.ext (by simp [l, zsmul_eq_mul]; ring)
    have h2 : (2 : ℤ) • t = 2 * t := by simp [zsmul_eq_mul]
    have hself : D.riemannChar t ⟨2 * t, h2t⟩ = 1 := by
      simp [AppellHumbertData.riemannChar_apply, two_mul, map_add, D.riemannForm_self]
    rw [hl, AddChar.map_sub_eq_div, ← D.riemannChar_zsmul_apply, h2,
      D.riemannChar_eq_one_of_mem h2t, _root_.one_apply, hself, div_one]
  calc D.twistedTranslate (u + u) (L.translatedTheta t) 0
      = (Dθ.semichar l : ℂ) := h0
    _ = -1 := by simp [Dθ, hsig, hrc]

/-- If {lean}`2 * t ∈ L.lattice`, {lean}`N * u ∈ L.lattice`, and {lean}`l ∈ L.lattice`, then
shifting the translation parameter {lean}`u` by $`2 \cdot N \cdot l` leaves
$`T_u` applied to {lean}`L.translatedTheta t` unchanged. -/
theorem twistedTranslate_translatedTheta_add_two_mul (L : PeriodPair) {t u l : ℂ} {N : ℕ}
    (h2t : 2 * t ∈ L.lattice) (hu : (N : ℂ) * u ∈ L.lattice) (hl : l ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate (u + 2 * N * l) (L.translatedTheta t) =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) := by
  have hNu : N • u ∈ L.lattice := by simpa [nsmul_eq_mul] using hu
  have hmul : u + 2 * (N : ℂ) * l = u + (2 * N) • l := by simp [nsmul_eq_mul, mul_assoc]
  simpa only [hmul, AppellHumbertData.twistedTranslate_add_ofAddChar] using
    AppellHumbertData.twistedTranslate_add_two_mul_nsmul_of_mem_thetaSpace
      (L.translatedTheta_mem_thetaSpace t) hNu (L.semichar_translatedTheta_sq_eq_one h2t ⟨l, hl⟩)

/-- Invariance of twisted translates of {lean}`L.translatedTheta t` under congruences
$`u' - u = 2 \cdot N \cdot l` when {lean}`2 * t ∈ L.lattice`, {lean}`N * u ∈ L.lattice`, and
{lean}`l ∈ L.lattice`. -/
theorem twistedTranslate_translatedTheta_eq_of_sub_eq_two_mul (L : PeriodPair) {t u u' l : ℂ}
    {N : ℕ} (h2t : 2 * t ∈ L.lattice) (hu : (N : ℂ) * u ∈ L.lattice) (hl : l ∈ L.lattice)
    (hsub : u' - u = 2 * N * l) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate u' (L.translatedTheta t) =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) := by
  have hu' : u' = u + 2 * N * l := eq_add_of_sub_eq' hsub
  rw [hu', L.twistedTranslate_translatedTheta_add_two_mul h2t hu hl]

/-- For a half-period {lean}`t` ({lean}`2 * t ∈ L.lattice`) and $`n : \mathbb{Z}` with
{lean}`n * u ∈ L.lattice`, the dilated twisted translate $`z \mapsto (T_u \theta)(n z)`, where
$`\theta` is {lean}`L.translatedTheta t` lies in $`\operatorname{thetaSpace}(|n|^2 \cdot D_\theta)`,
where $`D_\theta` is the sum of {lean}`ZLattice.sigmaSignData L.lattice` and
{lean}`AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)`. -/
theorem twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace (L : PeriodPair) {t u : ℂ}
    (h2t : 2 * t ∈ L.lattice) {n : ℤ} (hu : (n : ℂ) * u ∈ L.lattice) :
    (fun z : ℂ ↦
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (n * z)) ∈
      (n.natAbs ^ 2 • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  have hnu : n • u ∈ L.lattice := by simpa [zsmul_eq_mul] using hu
  set Dθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  have hfun : (fun z : ℂ ↦
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (n * z)) =
      fun z : ℂ ↦ Dθ.twistedTranslate u (L.translatedTheta t) (n • z) := by
    ext z
    rw [AppellHumbertData.twistedTranslate_add_ofAddChar, zsmul_eq_mul]
  rw [hfun]
  exact AppellHumbertData.twistedTranslate_comp_zsmul_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) (L.semichar_translatedTheta_sq_eq_one h2t) hnu

/-- For {lean}`t ∉ L.lattice`, the twisted translate $`T_u` applied to {lean}`L.translatedTheta t`
vanishes at {lean}`w` if and only if {lean}`w + u + t ∈ L.lattice`. -/
theorem twistedTranslate_translatedTheta_apply_eq_zero_iff (L : PeriodPair) {t u : ℂ}
    (ht : t ∉ L.lattice) (w : ℂ) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) w = 0 ↔
      w + u + t ∈ L.lattice := by
  simp [AppellHumbertData.twistedTranslate_apply, exp_ne_zero, L.translatedTheta_eq_zero_iff ht]

end PeriodPair
