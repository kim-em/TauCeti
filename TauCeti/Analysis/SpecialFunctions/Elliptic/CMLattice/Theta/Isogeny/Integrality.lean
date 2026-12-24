/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.IntegralCoefficients
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Pullback
import TauCeti.RingTheory.PowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isogenies and torsion translates act integrally on CM theta series

Let $`(L, t, a_1)` be a CM lattice for a squarefree $`d \equiv 7 \pmod 8`
({name}`PeriodPair.IsCMLattice`), and let $`\iota`, from $`\mathbb{C}`, be a ring homomorphism into
an ultrametric normed field $`K` (closed unit ball $`\mathcal{O}` = {name}`Subring.unitClosedBall`
$`K`). Write $`\theta` = {name}`PeriodPair.translatedTheta` of $`L` at $`t`,
$`y = \operatorname{translatedY}(L, t, a_1)`, and $`\mathcal{O}[\![y]\!]` for
{name}`PowerSeries.substSubring` over $`\mathcal{O}` of the image under $`\iota` of the
{name}`TauCeti.taylorSeries` of $`y` at $`0`.

* {forward}`PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul`:
  under a degree-$`N` isogeny $`z \mapsto a \cdot z` from $`L` to a lattice $`L'` with CM point
  $`t'`, a degree-$`k` section $`g` with integral torsion values has rescaled series in
  $`(\theta^N)^k \cdot \mathcal{O}[\![y]\!]`.
* {forward}`PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul`:
  rescaling $`\theta'` lies in $`\theta^N \cdot \mathcal{O}[\![y]\!]` for any CM point $`t'` of
  $`L'`.
* {forward}`PeriodPair.IsCMLattice.rescale_map_taylorSeries_translatedY_mem_substSubring`: if $`L'`
  is also a CM lattice ({forward_lean}`PeriodPair.IsCMLattice d t' a₁'`) and
  $`a \cdot \Lambda \le \Lambda'`, rescaling $`y'` lies in $`\mathcal{O}[\![y]\!]`.
* {forward}`PeriodPair.IsCMLattice.norm_map_le_one_of_smul_le`: if $`L'` is also a CM lattice
  ({forward_lean}`PeriodPair.IsCMLattice d t' a₁'`) and $`a \cdot \Lambda \le \Lambda'`, then
  $`\|\iota a\| \le 1`.

Finally,
{forward}`PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_twistedTranslate_translatedTheta_eq_pow_mul`
shows that for $`\delta \ne 0`, a degree-$`N` self-isogeny $`\operatorname{conj}(\delta)` of $`L`,
and $`\delta \cdot v \in \Lambda`, rescaling $`T_v \theta` lies in
$`\theta^N \cdot \mathcal{O}[\![y]\!]`.

## Provenance

The underlying integrality of formal-group expansions of isogenies of elliptic curves with good
reduction is classical (see J. H. Silverman, _The Arithmetic of Elliptic Curves_, Chapter IV and
Chapter VII). The CM theta-series formulation and proofs here are adapted from the source's pullback
lemma for integral theta sections, its pullback lemma for theta, its lemma on rescaling y into the
integral series ring, its norm bound for maps between lattices, and its pullback lemma for twisted
translates of theta in [Lib/CM/Integrality/IsogenyIntegrality.lean][IsogenyIntegrality] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache
2.0, Copyright 2026 Anthropic, PBC), generalized to {name}`PeriodPair.IsCMLattice` (squarefree
$`d \equiv 7 \pmod 8`) and any ultrametric normed field $`K`.

[IsogenyIntegrality]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IsogenyIntegrality.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Complex PowerSeries TauCeti
open scoped ComplexConjugate NNReal Pointwise Real

namespace PeriodPair.IsCMLattice

section Helpers

private theorem norm_twistedTranslate_translatedTheta_zero_le_one_of_isCMPoint {L' : PeriodPair}
    {d : ℕ} {t' : ℂ} (h' : L'.IsCMPoint d t') (hd : d % 8 = 7) (hsq : Squarefree d)
    {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L'.lattice) :
    ‖ι ((ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') 0)‖ ≤ 1 := by
  obtain ⟨c, t₁, a₁', hc⟩ := L'.exists_isCMLattice_smul fun _ hl ↦ h'.cmOmega_mul_mem hl
  have hsub : t₁ - (c : ℂ) * t' ∈ (c • L').lattice := hc.isCMPoint.sub_mem_lattice hd (h'.smul c)
  have hθ_eq : (c • L').translatedTheta ((c : ℂ) * t') = (c • L').translatedTheta t₁ :=
    (PeriodPair.translatedTheta_eq_of_sub_mem hsub).symm
  have hcu : (n : ℂ) * ((c : ℂ) * u) ∈ (c • L').lattice := by
    rwa [mul_left_comm, PeriodPair.mul_mem_lattice_smul_iff]
  rw [← L'.twistedTranslate_translatedTheta_smul c t' u 0, mul_zero, hθ_eq]
  exact hc.isNormalizedPointed.norm_twistedTranslate_translatedTheta_zero_le_one ι
    (hc.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι) hn hcu

end Helpers

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- *Pullback of integral theta sections under a CM isogeny.* If {lean}`a` is an isogeny of degree
{lean}`N` from a CM lattice {lean}`L` to a lattice {lean}`L'` with CM point {lean}`t'` (for
squarefree $`d \equiv 7 \pmod 8`), and {lean}`g` is a theta function of degree {lean}`k` for
$`(L', t')` with integral torsion values at {lean}`ι`, then the rescaled series
{lean}`((taylorSeries g 0).map ι).rescale (ι a)` lies in
$`(\theta_L^N)^k \cdot \mathcal{O}[\![y_L]\!]`. -/
theorem exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul (h : L.IsCMLattice d t a₁)
    {L' : PeriodPair} {t' : ℂ} (h' : L'.IsCMPoint d t') (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {a : ℂ} {N k : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L'.lattice a N)
    {g : ℂ → ℂ}
    (hg : g ∈ (k • (ZLattice.sigmaSignData L'.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace)
    (hg_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L'.lattice →
      ‖ι ((k • ZLattice.sigmaSignData L'.lattice).torsionValue g u)‖ ≤ 1) :
    ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y,
      ((taylorSeries g 0).map ι).rescale (ι a) =
        (((taylorSeries (L.translatedTheta t) 0).map ι) ^ N) ^ k * u := by
  have hmem := h.isCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny h' hd hiso hg
  have hres := h.isNormalizedPointed.exists_map_taylorSeries_eq_translatedTheta_pow_mul ι
    (h.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι) hmem
    (fun _ _ hn hnu ↦ norm_map_torsionValue_comp_mul_le_one hiso ι hg_int hn hnu)
  have han : AnalyticAt ℂ g 0 :=
    (AppellHumbertData.differentiable_of_mem_thetaSpace hg).analyticAt 0
  simpa only [taylorSeries_comp_mul_left_zero han, ← PowerSeries.rescale_map, pow_mul'] using hres

/-- *Pullback of $`\theta` under a CM isogeny.* Under an isogeny $`z \mapsto a \cdot z` of degree
{lean}`N` from a CM lattice {lean}`L` to a lattice {lean}`L'` with CM point {lean}`t'` (for
squarefree $`d \equiv 7 \pmod 8`), the rescaled series of $`\theta_{L', t'}` lies in
$`\theta_L^N \cdot \mathcal{O}[\![y_L]\!]`. -/
theorem exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul (h : L.IsCMLattice d t a₁)
    {L' : PeriodPair} {t' : ℂ} (h' : L'.IsCMPoint d t') (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {a : ℂ} {N : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L'.lattice a N) :
    ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y,
      ((taylorSeries (L'.translatedTheta t') 0).map ι).rescale (ι a) =
        ((taylorSeries (L.translatedTheta t) 0).map ι) ^ N * u := by
  have hres := h.exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul h' hd hsq ι hiso
    (k := 1) (by rw [one_nsmul]; exact L'.translatedTheta_mem_thetaSpace t') fun _ _ hn hnu ↦ by
      rw [one_nsmul, AppellHumbertData.torsionValue_def]
      exact norm_twistedTranslate_translatedTheta_zero_le_one_of_isCMPoint h' hd hsq ι hn hnu
  simpa only [pow_one] using hres

/-- *Pullback of $`y` under a CM isogeny.* If {lean}`L` and {lean}`L'` are CM lattices for
squarefree $`d \equiv 7 \pmod 8` and {lean}`a • L.lattice ≤ L'.lattice`, then the rescaled series of
$`y_{L'}` lies in $`\mathcal{O}[\![y_L]\!]`. -/
theorem rescale_map_taylorSeries_translatedY_mem_substSubring (h : L.IsCMLattice d t a₁)
    {L' : PeriodPair} {t' a₁' : ℂ} (h' : L'.IsCMLattice d t' a₁') (hd : d % 8 = 7)
    (hsq : Squarefree d) (ι : ℂ →+* K) {a : ℂ} (ha : a • L.lattice ≤ L'.lattice) :
    ((taylorSeries (L'.translatedY t' a₁') 0).map ι).rescale (ι a) ∈
      PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  have hiso := ZLattice.isIsogeny_relIndex L.lattice ha
  have hcube_eq : (taylorSeries (L'.cubicSection t' a₁') 0).map ι =
      (taylorSeries (L'.translatedY t' a₁') 0).map ι *
        ((taylorSeries (L'.translatedTheta t') 0).map ι) ^ 3 := by
    have hm : L'.monomialSection t' a₁' 0 0 1 = L'.cubicSection t' a₁' := by
      simp [PeriodPair.monomialSection_eq_mul_pow]
    have h0 := congrArg (PowerSeries.map ι)
      (h'.isNormalizedPointed.taylorSeries_monomialSection 0 0 1)
    simpa only [hm, map_mul, map_pow, pow_zero, pow_one, one_mul, zero_mul, zero_add,
      mul_comm] using h0
  have hcube := h.exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul h'.isCMPoint hd hsq ι
    hiso (L'.cubicSection_mem_thetaSpace h'.isNormalizedPointed.two_mul_mem a₁')
    fun _ _ hn hnu ↦ by
      rw [AppellHumbertData.torsionValue_def]
      exact h'.isNormalizedPointed.norm_twistedTranslate_cubicSection_zero_le_one ι
        (h'.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι) hn hnu
  rw [hcube_eq] at hcube
  have hθ (P : PeriodPair) {s : ℂ} (hs : s ∉ P.lattice) :
      constantCoeff ((taylorSeries (P.translatedTheta s) 0).map ι) = 1 := by
    rw [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, P.translatedTheta_zero hs,
      map_one]
  exact PowerSeries.rescale_mem_substSubring_of_mul_pow
    (hθ L h.isNormalizedPointed.notMem) (hθ L' h'.isNormalizedPointed.notMem)
    (h.exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul h'.isCMPoint hd hsq ι hiso) hcube

/-- *Isogeny multipliers between CM lattices are integral.* If {lean}`L` and {lean}`L'` are CM
lattices for squarefree $`d \equiv 7 \pmod 8` and {lean}`a • L.lattice ≤ L'.lattice`, then
{lean}`‖ι a‖ ≤ 1` for every ring homomorphism {lean}`ι : ℂ →+* K` into an ultrametric normed field
{lean}`K`. -/
theorem norm_map_le_one_of_smul_le (h : L.IsCMLattice d t a₁) {L' : PeriodPair} {t' a₁' : ℂ}
    (h' : L'.IsCMLattice d t' a₁') (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {a : ℂ}
    (ha : a • L.lattice ≤ L'.lattice) : ‖ι a‖ ≤ 1 :=
  Subring.mem_unitClosedBall.mp <| PowerSeries.mem_of_rescale_mem_substSubring
    (by rw [(h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y]
        exact one_mem _)
    (h'.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y
    (h.rescale_map_taylorSeries_translatedY_mem_substSubring h' hd hsq ι ha)

/-- *Pullback of a torsion translate of $`\theta` under a CM self-isogeny.* If $`\delta \ne 0`,
{lean}`conj δ` is a degree-{lean}`N` self-isogeny of a CM lattice {lean}`L` (squarefree
$`d \equiv 7 \pmod 8`), and {lean}`δ * v ∈ L.lattice`, then the rescaled series of $`T_v \theta`
lies in $`\theta^N \cdot \mathcal{O}[\![y]\!]`. -/
theorem exists_rescale_map_taylorSeries_twistedTranslate_translatedTheta_eq_pow_mul
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K)
    {δ v : ℂ} {N : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N)
    (hδ : δ ≠ 0) (hv : δ * v ∈ L.lattice) :
    ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y,
      ((taylorSeries ((ZLattice.sigmaSignData L.lattice).twistedTranslate v
          (L.translatedTheta t)) 0).map ι).rescale (ι (conj δ)) =
        ((taylorSeries (L.translatedTheta t) 0).map ι) ^ N * u := by
  have hdisc := h.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι
  have hN : conj δ * δ = N := by
    have hnorm : ‖conj δ‖ ^ 2 = (N : ℝ) := mul_right_cancel₀
      (ZLattice.covolume_pos L.lattice MeasureTheory.volume).ne' hiso.norm_sq_mul_covolume
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← norm_conj, hnorm, Complex.ofReal_natCast]
  have hN_ne : N ≠ 0 := fun h0 ↦ by simp [h0, hδ] at hN
  have hNv : (N : ℂ) * v ∈ L.lattice := by rw [← hN, mul_assoc]; exact hiso.mul_mem hv
  have hres := h.isNormalizedPointed.exists_map_taylorSeries_eq_translatedTheta_pow_mul ι hdisc
    (h.isCMPoint.comp_mul_twistedTranslate_mem_thetaSpace_of_isIsogeny hd hiso hv
      (L.translatedTheta_mem_thetaSpace t)) fun _ _ hn hnu ↦ by
      have h1 := PeriodPair.norm_map_torsionValue_comp_mul_le_one (k := 1) hiso ι
        (fun _ _ hn' hnu' ↦ by
          rw [one_nsmul]
          exact (ZLattice.sigmaSignData L.lattice).norm_map_torsionValue_twistedTranslate_le_one ι
            (fun _ _ hn'' hnu'' ↦ by
              rw [AppellHumbertData.torsionValue_def]
              exact h.isNormalizedPointed.norm_twistedTranslate_translatedTheta_zero_le_one
                ι hdisc hn'' (by rwa [nsmul_eq_mul] at hnu''))
            hN_ne (by rwa [nsmul_eq_mul]) hn' (by rwa [nsmul_eq_mul])) hn hnu
      simpa only [one_mul] using h1
  simpa only [taylorSeries_comp_mul_left_zero
    (((ZLattice.sigmaSignData L.lattice).differentiable_twistedTranslate v
      (L.differentiable_translatedTheta t)).analyticAt 0), ← PowerSeries.rescale_map] using hres

end PeriodPair.IsCMLattice
