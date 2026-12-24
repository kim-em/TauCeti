/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Theta
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Transport
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Lattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Division
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.TranslateCongruence
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugate translates of the theta function of a CM lattice

Let $`(L, t, a_1)` and $`(L', t', \sigma a_1)` be CM lattices for $`\omega = (1 + \sqrt{-}d) / 2`,
$`d \equiv 7 \pmod{8}` ({name}`PeriodPair.IsCMLattice`), where $`\sigma` is a field automorphism of
$`\mathbb{C}` with $`\sigma \omega = \omega`. Write $`\theta`, $`\theta'` for the translated theta
functions {forward_lean}`(L : PeriodPair).translatedTheta (t : ℂ)`,
{forward_lean}`(L' : PeriodPair).translatedTheta (t' : ℂ)`, $`T_y`, $`T'_y` for the twisted
translations by $`y` of $`L` and $`L'`, $`\sigma(F)` for a power series $`F` with $`\sigma` applied
to its coefficients, and $`\Theta_m`, $`\Theta'_m` for the theta functions of degree $`m` of
$`\theta`, $`\theta'`.

## Main results

* {forward}`PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`: for every $`z` there are $`u`
  and $`\mu` giving a section transport ({name}`PeriodPair.IsSectionTransport`) from $`(L, t)` to
  $`(L', t')` along $`\sigma` at $`(z, u)` with scalar $`\mu` (nonzero by
  {name}`PeriodPair.IsSectionTransport.ne_zero`), and with $`u = t` whenever $`\theta'(z) = 0`.
* {forward}`PeriodPair.IsCMPoint.exists_forall_apply_mul_eq_pow_mul`: in this situation, if
  $`\sigma a = a` and $`a \Lambda \subseteq \Lambda`, there is $`N` such that every entire $`g`
  whose Taylor series is $`\sigma(f)` for some $`f \in \Theta_m` satisfies
  $`g(a z) = \mu^{m N} \sigma(f(a u))`.
* {forward}`PeriodPair.IsCMLattice.eq_one_of_taylorSeries_twistedTranslate_eq_map`: if
  $`n s \Lambda \subseteq \Lambda`, $`\sigma(n s) = n s` and $`2 n^2 u \in \Lambda`, and the Taylor
  series of $`x \mapsto c\, T'_{s (2 n^2 z)} \theta'(n x)` is $`\sigma` applied to that of
  $`x \mapsto T_{s (2 n^2 u)} \theta(n x)`, then $`c = 1`.
* {forward}`PeriodPair.IsCMLattice.exists_taylorSeries_twistedTranslate_eq_map`: for any period
  {forward_lean}`(Ω : ℂ) ∈ (L : PeriodPair).lattice` and any finite $`S \subseteq \mathbb{C}` of
  elements having a nonzero integer multiple in {forward_lean}`(L : PeriodPair).lattice.leftOrder`,
  there is {forward_lean}`(v : ℂ) ∈ (L' : PeriodPair).lattice` such that $`\sigma` sends the Taylor
  series of $`T_{s \Omega} \theta` to that of $`T'_{s v} \theta'` for all $`s \in S`.

This file establishes the finite-set complex multiplication theorem for twisted translates of
$`\theta`: for any period {forward_lean}`(Ω : ℂ) ∈ (L : PeriodPair).lattice` of a CM lattice $`L`,
any finite set of $`\mathbb{Q}`-multiples of {forward_lean}`(L : PeriodPair).lattice.leftOrder`
admits a single period {forward_lean}`(v : ℂ) ∈ (L' : PeriodPair).lattice` such that $`\sigma`
conjugates the Taylor series of all translates $`T_{s \Omega} \theta` to $`T'_{s v} \theta'`.

## Proof

The first result is {name}`PeriodPair.IsNormalizedPointed.exists_conjugate_section` with $`Q = 1`
({name}`PeriodPair.IsCMLattice.taylorSeries_translatedTheta_eq_map`). For the second, transport
$`x \mapsto f(a x) \in \Theta_{m N}`
({name}`PeriodPair.IsCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny`); its transport and
$`x \mapsto g(a x)` are entire with the same Taylor series, so they are equal. For the third, put
$`p = n^2 s u` and $`p' = n^2 s z`, and evaluate at $`-n s z` with $`a = -n s`: there the translates
by $`2 p`, $`2 p'` take the values $`\theta(p)`, $`\theta'(p')`, and the transport of
$`x \mapsto \theta(n x)` relates $`\theta'(p')` to $`\theta(p)` with the same factor. So $`c = 1`
unless $`\theta(p) = 0`; then $`\theta'(p') = 0`, and the values at $`0`, which are $`-1` on both
sides ({name}`PeriodPair.twistedTranslate_translatedTheta_add_self_apply_zero`), give $`c = 1`. For
the fourth, when $`\Omega = 0` take $`v = 0`; when $`\Omega \ne 0`, pick a common nonzero integer
$`n` such that $`n \Lambda` contained in {forward_lean}`(L : PeriodPair).lattice.leftOrder` times
$`\Omega` and {forward_lean}`((n : ℤ) : ℂ) * (s : ℂ) ∈ (L : PeriodPair).lattice.leftOrder` for all
$`s \in S`, set $`w = \Omega / (2 n^2)`, and transport sections from $`L'` to $`L` along
{forward_lean}`(σ : ℂ ≃+* ℂ).symm`; then $`v = 2 n^2 w' \in \Lambda'` by
{name}`PeriodPair.IsSectionTransport.mul_mem_lattice_iff`, and for each $`s \in S` the transported
dilated translate vanishes at the simple zeros of $`x \mapsto T_{s \Omega} \theta(n x)`, so it is a
scalar multiple whose factor is $`1` by
{forward (full := PeriodPair.IsCMLattice.eq_one_of_taylorSeries_twistedTranslate_eq_map)}`eq_one_of_taylorSeries_twistedTranslate_eq_map`.

## References

* G. Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Theorem 5.4;
  J. S. Milne, _Complex Multiplication_, §9.17.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [grh/src/Lib/CM/ConjugateCurve.lean][ConjugateCurve], declarations the source's lemma on transport
  evaluated at multiples (here {forward}`PeriodPair.IsCMPoint.exists_forall_apply_mul_eq_pow_mul`),
  the source's lemma that the constant factor is $`1` (here
  {forward}`PeriodPair.IsCMLattice.eq_one_of_taylorSeries_twistedTranslate_eq_map`), the source's
  lemma producing a quadratic integer from a vanishing twisted translate of the theta function, and
  the source's lemma on conjugate twisted translates of the theta function (here
  {forward}`PeriodPair.IsCMLattice.exists_taylorSeries_twistedTranslate_eq_map`).

[ConjugateCurve]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/ConjugateCurve.lean
-/

public section

open TauCeti

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}

/-- *Conjugate sections of CM lattices.* Let $`(L, t, a_1)` and {lean}`(L', t', σ a₁)` be CM
lattices for $`d \equiv 7 \pmod{8}`, where $`\sigma \omega = \omega`. For every {lean}`z` there are
$`u` and $`\mu`, with $`u = t` if $`\theta'(z) = 0`, giving a section transport
{forward_lean}`PeriodPair.IsSectionTransport L L' t t' σ z u μ`. -/
theorem exists_conjugate_section_eq_map (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d) (hC' : L'.IsCMLattice d t' (σ a₁)) (z : ℂ) :
    ∃ u μ : ℂ, (L'.translatedTheta t' z = 0 → u = t) ∧
      IsSectionTransport L L' t t' (σ : ℂ →+* ℂ) z u μ := by
  obtain ⟨u, μ, -, hu, h⟩ :=
    hC.isNormalizedPointed.exists_conjugate_section σ hC'.isNormalizedPointed z
  rw [hC.taylorSeries_translatedTheta_eq_map hd σ hσ hC', mul_comm,
    L.inv_map_taylorSeries_translatedTheta_mul_cancel hC.isNormalizedPointed.notMem] at h
  simp only [one_pow, one_mul] at h
  exact ⟨u, μ, hu, isSectionTransport_iff.mpr h⟩

end PeriodPair.IsCMLattice

namespace PeriodPair.IsCMPoint

variable {L L' : PeriodPair} {d : ℕ} {t t' : ℂ}

/-- *Transport evaluated at multiples.* Let {lean}`t` be a CM point of {lean}`L` for
$`d \equiv 7 \pmod{8}`, and suppose that every theta function $`f` of degree $`m` of {lean}`L` has a
theta function of degree $`m` of {lean}`L'` whose Taylor series at $`0` is {lean}`σ` applied to that
of $`f` and whose value at {lean}`z` is $`\mu^m \sigma(f(u))` (as given by
{name}`PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`). If {lean}`σ a = a` and
$`a \Lambda \subseteq \Lambda`, there is $`N` such that every entire $`g` whose Taylor series at
$`0` is {lean}`σ` applied to that of such an $`f` satisfies $`g(a z) = \mu^{m N} \sigma(f(a u))`. -/
theorem exists_forall_apply_mul_eq_pow_mul (hC : L.IsCMPoint d t) (hd : d % 8 = 7)
    {σ : ℂ →+* ℂ} {z u μ a : ℂ}
    (transport : IsSectionTransport L L' t t' σ z u μ)
    (hσa : σ a = a) (ha : ∀ l ∈ L.lattice, a * l ∈ L.lattice) :
    ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
      Differentiable ℂ g → taylorSeries g 0 = PowerSeries.map σ (taylorSeries f 0) →
        g (a * z) = μ ^ (m * N) * σ (f (a * u)) := by
  obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (a := a) fun x hx ↦ by
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact ha l hl
  refine ⟨N, fun {m f g} hf hg hfg ↦ ?_⟩
  simpa [hσa] using transport.apply_mul_eq
    (hC.comp_mul_mem_thetaSpace_of_isIsogeny hC hd hN hf) hg hfg

end PeriodPair.IsCMPoint

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}

/-- *The constant factor is $`1`.* Let $`(L, t, a_1)` and {lean}`(L', t', σ a₁)` be CM lattices for
$`d \equiv 7 \pmod{8}`, where $`\sigma \omega = \omega`, and let {lean}`z`, {lean}`u`, {lean}`μ`
give a section transport ({name}`PeriodPair.IsSectionTransport`, as in
{name}`PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`). Let $`n : \mathbb{Z}` and {lean}`s`
with $`n s \Lambda \subseteq \Lambda`, $`\sigma(n s) = n s` and $`2 n^2 u \in \Lambda`. If the
Taylor series at $`0` of $`x \mapsto c\, T'_{s (2 n^2 z)} \theta'(n x)` is {lean}`σ` applied to that
of $`x \mapsto T_{s (2 n^2 u)} \theta(n x)`, where $`T`, $`T'` are the twisted translations of
{lean}`L`, {lean}`L'`, then $`c = 1`. -/
theorem eq_one_of_taylorSeries_twistedTranslate_eq_map (hC : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d)
    (hC' : L'.IsCMLattice d t' (σ a₁)) {n : ℤ} {s z u c μ : ℂ}
    (transport : IsSectionTransport L L' t t' (σ : ℂ →+* ℂ) z u μ)
    (hs : ∀ l ∈ L.lattice, n * s * l ∈ L.lattice) (hσs : σ (n * s) = n * s)
    (hu : 2 * n ^ 2 * u ∈ L.lattice)
    (hser : taylorSeries (fun x ↦ c * (ZLattice.sigmaSignData L'.lattice).twistedTranslate
        (s * (2 * n ^ 2 * z)) (L'.translatedTheta t') (n * x)) 0 =
      PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (fun x ↦
        (ZLattice.sigmaSignData L.lattice).twistedTranslate (s * (2 * n ^ 2 * u))
          (L.translatedTheta t) (n * x)) 0)) :
    c = 1 := by
  have h2t := hC.isNormalizedPointed.two_mul_mem
  obtain ⟨N, hN⟩ := hC.isCMPoint.exists_forall_apply_mul_eq_pow_mul hd transport
    (a := -(n * s)) (by simp [hσs])
    fun l hl ↦ by simpa using neg_mem (hs l hl)
  -- The translates by `2 p`, `p = n² s u`, at `-p`, and `θ(n x)`, transported.
  have h_shift := hN (L.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace h2t
    (by simpa [mul_assoc, mul_left_comm] using hs _ hu))
    ((((ZLattice.sigmaSignData L'.lattice).differentiable_twistedTranslate _
      (L'.differentiable_translatedTheta t')).comp (differentiable_id.const_mul _)).const_mul c)
    hser
  have hmem := L.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace (u := 0)
    (n := n) h2t (by simp)
  rw [AppellHumbertData.twistedTranslate_zero] at hmem
  have h_plain := hN (g := fun x ↦ L'.translatedTheta t' (n * x)) hmem (by fun_prop) (by
    rw [taylorSeries_comp_mul_left_zero ((L'.differentiable_translatedTheta t').analyticAt 0),
      taylorSeries_comp_mul_left_zero ((L.differentiable_translatedTheta t).analyticAt 0),
      hC.taylorSeries_translatedTheta_eq_map hd σ hσ hC',
      ← PowerSeries.rescale_map, map_intCast])
  have h_origin := apply_eq_of_taylorSeries_eq_map hser
  simp only [mul_zero] at h_origin
  have h_double (v : ℂ) : s * (2 * n ^ 2 * v) = n * (n * s * v) + n * (n * s * v) := by ring
  have h_neg (v : ℂ) : n * (-(n * s) * v) = -(n * (n * s * v)) := by ring
  simp only [h_double, h_neg, Function.comp_apply,
    AppellHumbertData.twistedTranslate_add_self_apply_neg] at h_shift h_plain h_origin
  rw [L.translatedTheta_even h2t, L'.translatedTheta_even hC'.isNormalizedPointed.two_mul_mem]
    at h_plain
  by_cases hp : L.translatedTheta t (n * (n * s * u)) = 0
  · have hq : L'.translatedTheta t' (n * (n * s * z)) = 0 := by simpa [hp] using h_plain
    rw [L.twistedTranslate_translatedTheta_add_self_apply_zero hC.isNormalizedPointed.notMem h2t hp,
      L'.twistedTranslate_translatedTheta_add_self_apply_zero hC'.isNormalizedPointed.notMem
        hC'.isNormalizedPointed.two_mul_mem hq] at h_origin
    simpa using h_origin
  · rw [← h_plain] at h_shift
    exact (mul_eq_right₀ (by rw [h_plain]; simp [transport.ne_zero, hp])).1 h_shift

/-- Bundled {lean}`σ`-conjugation facts shared by the translate-transport helpers below. -/
private structure ConjugateSetup (L L' : PeriodPair) (d : ℕ) (t t' a₁ : ℂ) (σ : ℂ ≃+* ℂ) where
  hC : L.IsCMLattice d t a₁
  hd : d % 8 = 7
  hσ_symm : σ.symm (cmOmega d) = cmOmega d
  hC' : L'.IsCMLattice d t' (σ a₁)
  hC_symm : L.IsCMLattice d t (σ.symm (σ a₁))
  hfix_symm : ∀ a ∈ L.lattice.leftOrder, σ.symm a = a
  hleft_eq : L.lattice.leftOrder = L'.lattice.leftOrder

private theorem ConjugateSetup.of (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ)
    (hσ : σ (cmOmega d) = cmOmega d) (h' : L'.IsNormalizedPointed t' (σ a₁)) :
    ConjugateSetup L L' d t t' a₁ σ :=
  have hσ_symm : σ.symm (cmOmega d) = cmOmega d := (RingEquiv.symm_apply_eq σ).mpr hσ.symm
  { hC
    hd
    hσ_symm
    hC' := hC.of_isNormalizedPointed_map hd σ h'
    hC_symm := by simpa using hC
    hfix_symm := fun _ ha ↦ L.map_eq_self_of_cmOmega_mem hC.isCMPoint.cmOmega_mem_leftOrder
      (σ := (σ.symm : ℂ →+* ℂ)) hσ_symm ha
    hleft_eq := hC.leftOrder_eq_of_galConjugate hd σ h' }

/-- Zero transfer for dilated translates: under a reverse section transport from {lean}`L'` to
{lean}`L` along {lean}`σ.symm` matching {lean}`w` in {lean}`L` with {lean}`w'` in {lean}`L'`, if
$`n \Lambda` contained in {lean}`L.lattice.leftOrder` times $`2 n^2 w` and
{forward_lean}`((n : ℤ) : ℂ) * (s : ℂ) ∈ (L : PeriodPair).lattice.leftOrder`, then any entire
function {lean}`g` whose Taylor series at $`0` is {lean}`σ.symm` applied to that of the dilated
translate $`z \mapsto (T'_{s (2 n^2 w')} \theta')(n z)` in the degree-{lean}`n.natAbs ^ 2` theta
space for $`(L', t')` vanishes at every zero of $`z \mapsto (T_{s (2 n^2 w)} \theta)(n z)`. -/
private theorem apply_eq_zero_of_twistedTranslate_eq_zero {σ : ℂ ≃+* ℂ}
    (setup : ConjugateSetup L L' d t t' a₁ σ) {n : ℤ} (h2n2 : (2 * n ^ 2 : ℂ) ≠ 0) {s w w' μ : ℂ}
    (transport : IsSectionTransport L' L t' t (σ.symm : ℂ →+* ℂ) w w' μ)
    (hΛ : ∀ l ∈ L.lattice, ∃ a ∈ L.lattice.leftOrder, a * (2 * n ^ 2 * w) = (n : ℂ) * l)
    (hs : (n : ℂ) * s ∈ L.lattice.leftOrder) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h_sec : (fun z : ℂ ↦ (ZLattice.sigmaSignData L'.lattice).twistedTranslate
        (s * (2 * n ^ 2 * w')) (L'.translatedTheta t') (n * z)) ∈
      (n.natAbs ^ 2 • (ZLattice.sigmaSignData L'.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace)
    (hg_ser : taylorSeries g 0 = PowerSeries.map (σ.symm : ℂ →+* ℂ) (taylorSeries
      (fun z : ℂ ↦ (ZLattice.sigmaSignData L'.lattice).twistedTranslate
        (s * (2 * n ^ 2 * w')) (L'.translatedTheta t') (n * z)) 0))
    {z : ℂ} (hz : (ZLattice.sigmaSignData L.lattice).twistedTranslate
      (s * (2 * n ^ 2 * w)) (L.translatedTheta t) (n * z) = 0) : g z = 0 := by
  have hz_mem : n * z + s * (2 * n ^ 2 * w) + t ∈ L.lattice :=
    (L.twistedTranslate_translatedTheta_apply_eq_zero_iff
      setup.hC.isNormalizedPointed.notMem _).mp hz
  have h2_mem : 2 * n * z + 2 * s * (2 * n ^ 2 * w) ∈ L.lattice := by
    convert sub_mem (zsmul_mem hz_mem 2) setup.hC.isNormalizedPointed.two_mul_mem using 1
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  obtain ⟨b, hb, hbw⟩ := hΛ _ h2_mem
  have hz_eq : z = (b - (n * s + n * s)) * w :=
    mul_left_cancel₀ h2n2 (by linear_combination hbw.symm)
  have hpt (u : ℂ) : n * ((b - (n * s + n * s)) * u) + s * (2 * n ^ 2 * u) = n * b * u := by ring
  have hnb : (n : ℂ) * b ∈ L.lattice.leftOrder := mul_mem (Subalgebra.intCast_mem _ n) hb
  have hθ_zero := transport.apply_mul_eq_zero_iff (m := 1)
    setup.hC'.isNormalizedPointed.two_mul_mem
    (Submodule.mem_leftOrder_iff.mp (setup.hleft_eq ▸ hnb))
    (by simpa only [one_smul] using L'.translatedTheta_mem_thetaSpace t')
    (L.differentiable_translatedTheta t)
    transport.taylorSeries_translatedTheta_eq_map
  rw [RingHom.coe_coe, setup.hfix_symm _ hnb,
    L.translatedTheta_eq_zero_iff setup.hC.isNormalizedPointed.notMem,
    L'.translatedTheta_eq_zero_iff setup.hC'.isNormalizedPointed.notMem] at hθ_zero
  rw [hz_eq, hpt w] at hz_mem
  have hbw' : n * b * w' + t' ∈ L'.lattice := hθ_zero.mp hz_mem
  rw [hz_eq]
  have hdiff : b - (n * s + n * s) ∈ L.lattice.leftOrder := sub_mem hb (add_mem hs hs)
  have hg_zero := transport.apply_mul_eq_zero_iff setup.hC'.isNormalizedPointed.two_mul_mem
    (Submodule.mem_leftOrder_iff.mp (setup.hleft_eq ▸ hdiff)) h_sec hg hg_ser
  rw [RingHom.coe_coe, setup.hfix_symm _ hdiff] at hg_zero
  refine hg_zero.mpr ?_
  rw [L'.twistedTranslate_translatedTheta_apply_eq_zero_iff setup.hC'.isNormalizedPointed.notMem,
    hpt w']
  exact hbw'

/-- Transporting a single translated theta function: given a reverse section transport from
{lean}`L'` to {lean}`L` along {lean}`σ.symm` matching {lean}`w` in {lean}`L` with {lean}`w'` in
{lean}`L'`, if $`2 n^2 w \in \Lambda`, $`n \Lambda` contained in {lean}`L.lattice.leftOrder` times
$`2 n^2 w`, and {forward_lean}`((n : ℤ) : ℂ) * (s : ℂ) ∈ (L : PeriodPair).lattice.leftOrder`, then
{lean}`σ` sends the Taylor series at $`0` of $`T_{s (2 n^2 w)} \theta` to that of
$`T'_{s (2 n^2 w')} \theta'`. -/
private theorem taylorSeries_twistedTranslate_eq_map_of_transport {σ : ℂ ≃+* ℂ}
    (setup : ConjugateSetup L L' d t t' a₁ σ) {n : ℤ} (hn : n ≠ 0) (h2n2 : (2 * n ^ 2 : ℂ) ≠ 0)
    {s w w' μ : ℂ} (transport : IsSectionTransport L' L t' t (σ.symm : ℂ →+* ℂ) w w' μ)
    (hΩ' : 2 * n ^ 2 * w ∈ L.lattice) (hv : 2 * n ^ 2 * w' ∈ L'.lattice)
    (hΛ : ∀ l ∈ L.lattice, ∃ a ∈ L.lattice.leftOrder, a * (2 * n ^ 2 * w) = (n : ℂ) * l)
    (hs : (n : ℂ) * s ∈ L.lattice.leftOrder) :
    taylorSeries ((ZLattice.sigmaSignData L'.lattice).twistedTranslate (s * (2 * n ^ 2 * w'))
        (L'.translatedTheta t')) 0 =
      PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries
        ((ZLattice.sigmaSignData L.lattice).twistedTranslate (s * (2 * n ^ 2 * w))
          (L.translatedTheta t)) 0) := by
  have hs' : ∀ l ∈ L'.lattice, (n : ℂ) * s * l ∈ L'.lattice :=
    Submodule.mem_leftOrder_iff.mp (setup.hleft_eq ▸ hs)
  have h_sec := L'.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace
    (u := s * (2 * n ^ 2 * w')) (n := n) setup.hC'.isNormalizedPointed.two_mul_mem
    (by simpa [mul_assoc, mul_left_comm] using hs' _ hv)
  obtain ⟨g, hg, hg_ser, -⟩ := isSectionTransport_iff.mp transport h_sec
  have h_target := L.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace
    (u := s * (2 * n ^ 2 * w)) (n := n) setup.hC.isNormalizedPointed.two_mul_mem
    (by simpa [mul_assoc, mul_left_comm] using Submodule.mem_leftOrder_iff.mp hs _ hΩ')
  -- `g` vanishes at every (simple) zero of `z ↦ (T_{s (2 n² w)} θ)(n z)`, so `g = c • target`.
  obtain ⟨c, hc⟩ := AppellHumbertData.exists_eq_smul_of_mem_thetaSpace hg h_target
    (fun _ hz ↦ L.deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero
      setup.hC.isNormalizedPointed.notMem _ _ (Int.cast_ne_zero.mpr hn) hz)
    (fun _ hz ↦ apply_eq_zero_of_twistedTranslate_eq_zero setup h2n2 transport hΛ hs
      (AppellHumbertData.differentiable_of_mem_thetaSpace hg) h_sec hg_ser hz)
  have hg_eq : g = fun z ↦ c * (ZLattice.sigmaSignData L.lattice).twistedTranslate
      (s * (2 * n ^ 2 * w)) (L.translatedTheta t) (n * z) :=
    funext fun z ↦ by rw [hc, Pi.smul_apply, smul_eq_mul]
  subst hg_eq
  obtain rfl : c = 1 := setup.hC'.eq_one_of_taylorSeries_twistedTranslate_eq_map
    setup.hd σ.symm setup.hσ_symm setup.hC_symm transport hs' (setup.hfix_symm _ hs) hv hg_ser
  -- Undo the `n`-rescaling and apply `σ`.
  simp only [one_mul] at hg_ser
  rw [taylorSeries_comp_mul_left_zero
      (((ZLattice.sigmaSignData L.lattice).differentiable_twistedTranslate _
        (L.differentiable_translatedTheta t)).analyticAt 0),
    taylorSeries_comp_mul_left_zero
      (((ZLattice.sigmaSignData L'.lattice).differentiable_twistedTranslate _
        (L'.differentiable_translatedTheta t')).analyticAt 0),
    ← PowerSeries.rescale_map, map_intCast] at hg_ser
  have hser' := PowerSeries.rescale_injective (Int.cast_ne_zero.mpr hn) hg_ser
  have hmap := congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) hser'
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, RingEquiv.comp_symm, PowerSeries.map_id,
    id_eq] at hmap
  exact hmap.symm

/-- *Conjugate translates on a finite set.* Let $`(L, t, a_1)` be a CM lattice for
$`d \equiv 7 \pmod{8}`, {lean}`σ` a field automorphism of $`\mathbb{C}` with
$`\sigma \omega = \omega`, and {lean}`(L', t', σ a₁)` a normalised pointed lattice. For any period
{lean}`Ω ∈ L.lattice` and every finite set $`S \subseteq \mathbb{C}` of elements having a nonzero
integer multiple in {lean}`L.lattice.leftOrder`, there is a period
{forward_lean}`(v : ℂ) ∈ (L' : PeriodPair).lattice` such that, for all $`s \in S`, the Taylor series
at $`0` of $`T'_{s v} \theta'` is {lean}`σ` applied to that of $`T_{s \Omega} \theta`.
-/
theorem exists_taylorSeries_twistedTranslate_eq_map (hC : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d)
    (h' : L'.IsNormalizedPointed t' (σ a₁)) {Ω : ℂ} (hΩ : Ω ∈ L.lattice)
    (S : Finset ℂ) (hS : ∀ s ∈ S, ∃ n : ℤ, n ≠ 0 ∧ (n : ℂ) * s ∈ L.lattice.leftOrder) :
    ∃ v ∈ L'.lattice, ∀ s ∈ S,
      taylorSeries ((ZLattice.sigmaSignData L'.lattice).twistedTranslate (s * v)
          (L'.translatedTheta t')) 0 =
        PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries
          ((ZLattice.sigmaSignData L.lattice).twistedTranslate (s * Ω)
            (L.translatedTheta t)) 0) := by
  let setup := ConjugateSetup.of hC hd σ hσ h'
  rcases eq_or_ne Ω 0 with rfl | hΩ_ne
  · refine ⟨0, zero_mem _, fun s _ ↦ ?_⟩
    simp only [mul_zero, AppellHumbertData.twistedTranslate_zero]
    exact hC.taylorSeries_translatedTheta_eq_map hd σ hσ setup.hC'
  · have hω := hC.isCMPoint.cmOmega_mem_leftOrder
    obtain ⟨m, hm_ne, hm⟩ :=
      L.exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice hω
        (im_cmOmega_ne_zero (by omega)) hΩ hΩ_ne
    obtain ⟨k, hk_ne, hSk⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem
      L.lattice.leftOrder.toSubmodule S (v := id)
      (fun s hs ↦ by
        obtain ⟨r, hr_ne, hr⟩ := hS s hs
        exact ⟨r, hr_ne, by simpa [zsmul_eq_mul] using hr⟩)
    let n : ℤ := m * k
    have hn : n ≠ 0 := mul_ne_zero hm_ne hk_ne
    have h2n2 : (2 * n ^ 2 : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hn))
    have hΛ : ∀ l ∈ L.lattice, ∃ a ∈ L.lattice.leftOrder, a * Ω = (n : ℂ) * l := fun l hl ↦ by
      obtain ⟨x, y, hxy⟩ := hm l hl
      refine ⟨(k : ℂ) * ((x : ℂ) + (y : ℂ) * cmOmega d),
        mul_mem (Subalgebra.intCast_mem _ k)
          (add_mem (Subalgebra.intCast_mem _ x) (mul_mem (Subalgebra.intCast_mem _ y) hω)), ?_⟩
      simp only [n, Int.cast_mul]
      linear_combination (k : ℂ) * hxy
    set w : ℂ := Ω / (2 * n ^ 2)
    have hw_eq : 2 * n ^ 2 * w = Ω := mul_div_cancel₀ Ω h2n2
    obtain ⟨w', μ, -, transport⟩ := setup.hC'.exists_conjugate_section_eq_map hd σ.symm
      setup.hσ_symm setup.hC_symm w
    have hv : 2 * n ^ 2 * w' ∈ L'.lattice := by
      have h := (transport.mul_mem_lattice_iff setup.hC'.isNormalizedPointed.two_mul_mem
        (a := ((2 * n ^ 2 : ℤ) : ℂ))
        (Submodule.mem_leftOrder_iff.mp (Subalgebra.intCast_mem _ _))).mp
      rw [map_intCast] at h
      push_cast at h
      exact h (hw_eq ▸ hΩ)
    refine ⟨2 * n ^ 2 * w', hv, fun s hsS ↦ ?_⟩
    have hns : (n : ℂ) * s ∈ L.lattice.leftOrder := by
      have hks : (k : ℂ) * s ∈ L.lattice.leftOrder := by simpa [zsmul_eq_mul] using hSk s hsS
      simpa only [n, Int.cast_mul, mul_assoc] using mul_mem (Subalgebra.intCast_mem _ m) hks
    rw [← hw_eq]
    exact taylorSeries_twistedTranslate_eq_map_of_transport setup hn h2n2 transport
      (hw_eq ▸ hΩ) hv (hw_eq ▸ hΛ) hns

end PeriodPair.IsCMLattice
