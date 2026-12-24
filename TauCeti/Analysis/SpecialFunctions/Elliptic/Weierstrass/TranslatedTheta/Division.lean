/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Proportional
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import TauCeti.Analysis.Complex.AppellHumbert.LatticeSigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Dividing theta sections along zeros of translated theta functions

For a period pair $`L` ({name}`PeriodPair`) and $`t \notin L.\mathrm{lattice}`, the translated
theta function {name}`PeriodPair.translatedTheta` applied to $`L` and $`t` has simple zeros on the
translate by $`-t` of the lattice {name}`PeriodPair.lattice` of $`L`
({name}`PeriodPair.analyticOrderAt_translatedTheta`). Consequently, for any $`a \ne 0` and
$`u : \mathbb{C}`, every zero of the scaled twisted translate
$`z \mapsto (T_u(\operatorname{translatedTheta}(L, t)))(a \cdot z)` is simple, supplying the
simple-zero hypothesis required of {name}`TauCeti.AppellHumbertData.exists_mul_eq_of_mem_thetaSpace`
and {name}`TauCeti.AppellHumbertData.exists_eq_smul_of_mem_thetaSpace` (when the scaled twisted
translate lies in a theta space).

Write $`D_{\theta} =`
{lean}`fun (L : PeriodPair) (t : ℂ) ↦ ZLattice.sigmaSignData L.lattice + TauCeti.AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)`
evaluated at $`L` and $`t` for the Appell–Humbert data whose theta space contains
{name}`PeriodPair.translatedTheta` applied to $`L` and $`t`
({name}`PeriodPair.translatedTheta_mem_thetaSpace`).

* {forward}`PeriodPair.deriv_translatedTheta_ne_zero`:
  $`\operatorname{deriv}(\operatorname{translatedTheta}(L, t))(z) \ne 0` whenever $`t` not in the
  lattice {name}`PeriodPair.lattice` of $`L` and $`z + t` in the lattice {name}`PeriodPair.lattice`
  of $`L`.
* {forward}`PeriodPair.deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero`: for $`t` not in the
  lattice {name}`PeriodPair.lattice` of $`L`, $`a \ne 0` and any Appell–Humbert data used for the
  twist, every zero of $`z \mapsto (T_u(\operatorname{translatedTheta}(L, t)))(a \cdot z)` is
  simple.
* {forward}`PeriodPair.exists_mul_translatedTheta_eq_of_mem_thetaSpace`: any section $`f` in the
  theta space {name}`TauCeti.AppellHumbertData.thetaSpace` of $`D'` vanishing at $`-t` factors as
  $`c \cdot \operatorname{translatedTheta}(L, t)` with $`c` in the theta space
  {name}`TauCeti.AppellHumbertData.thetaSpace` of $`D' - D_{\theta}`.
* {forward}`PeriodPair.thetaSpace_eq_span_translatedTheta`: for $`t` not in the lattice
  {name}`PeriodPair.lattice` of $`L`, the theta space {name}`TauCeti.AppellHumbertData.thetaSpace`
  of $`D_{\theta}` is the line spanned by {name}`PeriodPair.translatedTheta` applied to $`L` and
  $`t`, as twisting does not change the dimension of the theta space of
  $`\operatorname{sigmaSignData}(\operatorname{lattice}(L))`, which is $`1`.
* {forward}`PeriodPair.eq_apply_zero_smul_translatedTheta_of_mem_thetaSpace`: for $`t` not in the
  lattice {name}`PeriodPair.lattice` of $`L`, every section
  $`g \in \operatorname{thetaSpace}(D_{\theta})` satisfies
  $`g = g(0) \cdot \operatorname{translatedTheta}(L, t)`.
* {forward}`PeriodPair.finrank_thetaSpace_nsmul_translatedTheta`: for $`m \ne 0`, the degree-$`m`
  theta space $`\operatorname{thetaSpace}(m \cdot D_{\theta})` has dimension $`m`.

## Provenance

Adapted from the source's lemma that the derivative of the theta function is nonzero at its zeros,
the source's lemma that sections with a zero are bounded by constant multiples, the source's lemma
on the derivative of the scaled twisted translate of the theta function, and the source's lemma
dividing sections by the theta function in [grh/src/Lib/CM/Sigma/ThetaSections.lean][ThetaSections]
of grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from the source's CM lattices to {name}`PeriodPair`. The
general division theorems for theta functions, adapted from the source's lemma on differentiability
of a quotient of derivatives, the source's lemma dividing sections by the theta function and the
source's lemma that sections with a zero are bounded by constant multiples, live in
{module}`TauCeti.Analysis.Complex.AppellHumbert.Proportional`.

[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Complex Filter TauCeti
open scoped Topology

namespace PeriodPair

/-- For {lean}`t ∉ L.lattice`, every zero of {lean}`L.translatedTheta t` is simple. -/
theorem deriv_translatedTheta_ne_zero (L : PeriodPair) {t z : ℂ} (ht : t ∉ L.lattice)
    (hz : z + t ∈ L.lattice) : deriv (L.translatedTheta t) z ≠ 0 := by
  have h0 : L.translatedTheta t z = 0 := (L.translatedTheta_eq_zero_iff ht).mpr hz
  have hana : AnalyticAt ℂ (L.translatedTheta t) z :=
    (L.differentiable_translatedTheta t).analyticAt z
  rw [← hana.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero]
  simpa [h0, hz] using L.analyticOrderAt_translatedTheta ht z

/-- For {lean}`t ∉ L.lattice`, $`a \ne 0` and any Appell–Humbert data {lean}`D` (on any lattice),
every zero of the scaled twisted translate
$`z \mapsto (T_u(\operatorname{translatedTheta}(L, t)))(a \cdot z)` is simple. -/
theorem deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) {M : Submodule ℤ ℂ} (D : AppellHumbertData M) (u : ℂ) {a z : ℂ}
    (ha : a ≠ 0) (hz : D.twistedTranslate u (L.translatedTheta t) (a * z) = 0) :
    deriv (fun w : ℂ ↦ D.twistedTranslate u (L.translatedTheta t) (a * w)) z ≠ 0 := by
  have hθ : L.translatedTheta t (a * z + u) = 0 := by
    simpa [AppellHumbertData.twistedTranslate_apply, exp_ne_zero] using hz
  exact D.deriv_twistedTranslate_comp_mul_ne_zero u ha hz
    (L.deriv_translatedTheta_ne_zero ht ((L.translatedTheta_eq_zero_iff ht).mp hθ))

/-- Any section {lean}`f ∈ D'.thetaSpace` vanishing at $`-t` ({lean}`t ∉ L.lattice`) factors as
$`c \cdot \operatorname{translatedTheta}(L, t)` with $`c` in the theta space
{name}`TauCeti.AppellHumbertData.thetaSpace` of $`D' - D_{\theta}`, where $`D_{\theta} =`
{lean}`fun (L : PeriodPair) (t : ℂ) ↦ ZLattice.sigmaSignData L.lattice + TauCeti.AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)`
evaluated at $`L` and $`t` is the Appell–Humbert data whose theta space contains
{lean}`L.translatedTheta t`. For $`D' = (m + 1) \cdot D_{\theta}`,
$`D' - D_{\theta} = m \cdot D_{\theta}` by {name}`add_smul`, {name}`one_smul` and
{name}`add_sub_cancel_right`. -/
theorem exists_mul_translatedTheta_eq_of_mem_thetaSpace (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) {D' : AppellHumbertData L.lattice} {f : ℂ → ℂ}
    (hf : f ∈ D'.thetaSpace) (hf_neg : f (-t) = 0) :
    ∃ c ∈ (D' - (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace,
      c * L.translatedTheta t = f := by
  have h_zero (z : ℂ) (hz : L.translatedTheta t z = 0) : f z = 0 := by
    have hl : z + t ∈ L.lattice := (L.translatedTheta_eq_zero_iff ht).mp hz
    have hlaw := AppellHumbertData.apply_add_of_mem_thetaSpace hf ⟨z + t, hl⟩ (-t)
    have hadd : -t + (z + t) = z := by ring
    simpa [hadd, hf_neg] using hlaw
  exact AppellHumbertData.exists_mul_eq_of_mem_thetaSpace hf
    (L.translatedTheta_mem_thetaSpace t)
    (fun z hz ↦ L.deriv_translatedTheta_ne_zero ht ((L.translatedTheta_eq_zero_iff ht).mp hz))
    h_zero

/-- For $`t \notin \Lambda`, the theta space of degree one of $`\theta =`
{lean}`L.translatedTheta t` is the line $`\mathbb{C} \theta`. -/
theorem thetaSpace_eq_span_translatedTheta (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) :
    (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t)).thetaSpace = ℂ ∙ L.translatedTheta t := by
  refine eq_span_singleton_of_mem_of_finrank_eq_one
    (((ZLattice.isPositive_sigmaSignData L.lattice).finrank_thetaSpace_add_ofAddChar _).trans
      (ZLattice.finrank_thetaSpace_sigmaSignData L.lattice))
    (L.translatedTheta_mem_thetaSpace t) fun hθ ↦ ?_
  -- `θ (0) = 1`, while `θ = 0` would force `0 + t ∈ Λ`
  have h0 : L.translatedTheta t 0 = 0 := by rw [hθ, Pi.zero_apply]
  exact ht (by simpa using (L.translatedTheta_eq_zero_iff ht).mp h0)

/-- For {lean}`t ∉ L.lattice`, every section {lean}`g` in the degree-one theta space of
{lean}`L.translatedTheta t` is determined by its value at $`0`:
{lean}`g = g 0 • L.translatedTheta t`. -/
theorem eq_apply_zero_smul_translatedTheta_of_mem_thetaSpace (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) {g : ℂ → ℂ}
    (hg : g ∈ (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t)).thetaSpace) :
    g = g 0 • L.translatedTheta t := by
  rw [L.thetaSpace_eq_span_translatedTheta ht, Submodule.mem_span_singleton] at hg
  obtain ⟨c, rfl⟩ := hg
  simp [L.translatedTheta_zero ht]

/-- For any $`m \ne 0`, the degree-{lean}`m` theta space of {lean}`L.translatedTheta t` has
dimension {lean}`m`. -/
theorem finrank_thetaSpace_nsmul_translatedTheta (L : PeriodPair) (t : ℂ) {m : ℕ} (hm : m ≠ 0) :
    Module.finrank ℂ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace = m := by
  rw [smul_add, ← AppellHumbertData.ofAddChar_pow]
  refine (((ZLattice.isPositive_sigmaSignData L.lattice).nsmul
    hm).finrank_thetaSpace_add_ofAddChar _).trans ?_
  rw [ZLattice.sigmaSignData_def]
  exact ZLattice.finrank_thetaSpace_nsmul_appellHumbertData _ hm

end PeriodPair
