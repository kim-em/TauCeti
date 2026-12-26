/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.WittVector.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic completeness and endomorphism invariance for chart rings

Let $`A` be a $`p`-adically complete ring in which $`p` is not a unit, with tilt
$`A^\flat = \operatorname{PreTilt}(A, p)`, and let $`c`, of type {name}`TauCeti.Perfectoid.Chart`
with parameters $`p`, $`A` and $`f`, be a chart in $`A_{\inf} = W(A^\flat)` with constant ring
$`\Lambda = W(\operatorname{frobeniusFixedSubring}(A^\flat, p, f))`, uniformizer
$`z = [\varpi^\flat]`, Eisenstein element $`E`, and chart ring $`S \subseteq A_{\inf}`.

From $`\theta(z)^e \theta(A(z)) = -p` with $`\theta(A(z))` a unit, $`p` divides
$`\operatorname{untilt}(\varpi^\flat)^e` in $`A`, so $`A^\flat` is $`(\varpi^\flat)`-adically
complete without further completeness hypotheses on $`A`, and $`A_{\inf}` is complete and separated
for the $`(z)`-adic filtration. Together with $`s = a + z \cdot t` ($`a \in \Lambda`, $`t \in S`),
any ring endomorphism $`\sigma` of $`A_{\inf}` fixing $`\Lambda` pointwise satisfies
$`\delta \mid \sigma s - s` for every $`s \in S` whenever $`\delta \mid \sigma z - z`. Consequently,
any $`\tau` (a ring endomorphism of $`A`) commuting with $`\sigma` via $`\theta` (such as
{name}`WittVector.map` applied to {name}`PreTilt.map` of $`\tau`) that fixes $`\Lambda` and
$`\theta(z)` fixes $`\theta(s)` on $`S`.

## Main results

* {forward}`TauCeti.Perfectoid.Chart.isAdicComplete_span_z`: $`(z)`-adic completeness of
  $`A_{\inf}`, from the $`(\varpi^\flat)`-adic completeness of $`A^\flat` (the instance
  {name}`TauCeti.Perfectoid.Chart.isAdicComplete_span_uniformizer`).
* {forward}`TauCeti.Perfectoid.Chart.dvd_map_sub`: if $`\sigma` (a ring endomorphism of $`A_{\inf}`)
  fixes $`\Lambda` pointwise and $`\delta \mid \sigma z - z`, then $`\delta \mid \sigma s - s` for
  every $`s \in S`.
* {forward}`TauCeti.Perfectoid.Chart.map_fontaineTheta_eq_of_commute`,
  {forward}`TauCeti.Perfectoid.Chart.map_fontaineTheta_eq`: an endomorphism of $`A` fixing
  $`\Lambda` and $`\theta(z)` fixes $`\theta(s)` for every $`s \in S`.

## Provenance

Adapted from the source's divisibility lemma for endomorphisms fixing $`\Lambda` and the source's
lemma on endomorphisms fixing $`\theta(z)` in [src/Lib/PadicHodge/Kisin/Charts.lean][Charts] of
grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized to arbitrary ring endomorphisms.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §4.

[Charts]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Charts.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- The ring $`A_{\inf} = W(A^\flat)` is $`(z)`-adically complete for every chart {lean}`c`. -/
theorem isAdicComplete_span_z :
    IsAdicComplete (span {c.z}) (WittVector p (PreTilt A p)) := by
  have hcoeff : c.uniformizer ∣ c.z.coeff 0 := by rw [c.z_def, teichmuller_coeff_zero]
  simpa [Set.pair_eq_singleton] using
    WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero hcoeff hcoeff

/-- *Divisibility along an endomorphism fixing constants.* If $`\sigma` (a ring endomorphism of
$`A_{\inf}`) fixes the constants $`\Lambda` pointwise and $`\delta \mid \sigma z - z`, then
{lean}`δ ∣ σ s - s` for every $`s \in S`. -/
theorem dvd_map_sub (σ : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p))
    {δ : WittVector p (PreTilt A p)}
    (hconst : ∀ a, σ (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a)
    (hz : δ ∣ σ c.z - c.z) {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    δ ∣ σ s - s := by
  obtain ⟨F, rfl⟩ := c.mem_S.mp hs
  obtain ⟨r, hr⟩ := hz
  have := c.isAdicComplete_span_z
  let tail : ℕ → (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ :=
    fun k ↦ PowerSeries.mk fun j ↦ coeff (j + k) F
  refine IsAdicComplete.dvd_of_forall_eq_mul_add_pow_mul (I := span {c.z})
    (mem_span_singleton_self c.z) (fun k ↦ r * σ (c.seriesMap (tail (k + 1))))
    (fun n ↦ σ (c.seriesMap (tail n)) - c.seriesMap (tail n)) fun n ↦ ?_
  induction n with
  | zero =>
    have ht0 : tail 0 = F := PowerSeries.ext fun j ↦ by simp [tail]
    simp [ht0]
  | succ n ih =>
    have hstep : c.seriesMap (tail n) =
        WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
          (constantCoeff (tail n)) + c.z * c.seriesMap (tail (n + 1)) := by
      simpa [tail, add_assoc, add_comm 1] using c.seriesMap_eq_const_add_z_mul (tail n)
    have hdiff : σ (c.seriesMap (tail n)) - c.seriesMap (tail n) =
        δ * (r * σ (c.seriesMap (tail (n + 1)))) +
          c.z * (σ (c.seriesMap (tail (n + 1))) - c.seriesMap (tail (n + 1))) := by
      rw [hstep, map_add, map_mul, hconst]
      linear_combination σ (c.seriesMap (tail (n + 1))) * hr
    rw [ih, hdiff, Finset.sum_range_succ]; ring

/-- If {lean}`τ : A →+* A` and $`\sigma` (a ring endomorphism of $`A_{\inf}`) commute with
Fontaine's map $`\theta`, {lean}`σ` fixes the constants $`\Lambda` pointwise, and {lean}`τ` fixes
$`\theta(z)`, then {lean}`τ` fixes $`\theta(s)` for every $`s \in S`. -/
theorem map_fontaineTheta_eq_of_commute (τ : A →+* A)
    (σ : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p))
    (hcomm : ∀ x, fontaineTheta A p (σ x) = τ (fontaineTheta A p x))
    (hconst : ∀ a, σ (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a)
    (hz : τ (fontaineTheta A p c.z) = fontaineTheta A p c.z)
    {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    τ (fontaineTheta A p s) = fontaineTheta A p s := by
  have hiff (x : WittVector p (PreTilt A p)) :
      τ (fontaineTheta A p x) = fontaineTheta A p x ↔ c.E ∣ σ x - x := by
    rw [← mem_span_singleton, ← c.ker_fontaineTheta_eq_span_E, RingHom.mem_ker, map_sub, hcomm,
      sub_eq_zero]
  exact (hiff s).mpr (c.dvd_map_sub σ hconst ((hiff c.z).mp hz) hs)

/-- If a ring endomorphism {lean}`τ : A →+* A` induces a map on the tilt fixing $`\mathbb{F}_{p^f}`
pointwise and fixes $`\theta(z)`, then {lean}`τ` fixes $`\theta(s)` for every $`s \in S`. -/
theorem map_fontaineTheta_eq (τ : A →+* A)
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt A p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta A p c.z) = fontaineTheta A p c.z)
    {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    τ (fontaineTheta A p s) = fontaineTheta A p s := by
  refine c.map_fontaineTheta_eq_of_commute τ (WittVector.map (PreTilt.map p τ))
    (WittVector.theta_natural τ) (fun a ↦ ?_) hz hs
  have hcomp : (PreTilt.map p τ).comp (frobeniusFixedSubring (PreTilt A p) p f).subtype =
      (frobeniusFixedSubring (PreTilt A p) p f).subtype := RingHom.ext hconst
  rw [← RingHom.comp_apply, ← WittVector.map_comp, hcomp]

end TauCeti.Perfectoid.Chart
