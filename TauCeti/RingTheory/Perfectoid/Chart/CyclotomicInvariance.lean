/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.Perfectoid.Chart.Invariance
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic divisibility and endomorphism invariance for chart rings

Let $`C` be a complete perfectoid nonarchimedean field of residue characteristic $`p`, with
valuation ring $`\mathcal{O}[C]`, tilt
$`\mathcal{O}[C]^\flat = \operatorname{PreTilt}(\mathcal{O}[C], p)`, and
$`A_{\inf} = W(\mathcal{O}[C]^\flat)`. Fix $`\varepsilon \in \mathcal{O}[C]^\flat` such that
$`(\varepsilon^{1/p})^\sharp` is a primitive $`p`-th root of unity, with cyclotomic period
$`\mu = [\varepsilon] - 1` and shifted period $`\varphi^{-1}(\mu)`.

We show that any endomorphism $`g` of $`\mathcal{O}[C]^\flat` fixing $`\mathbb{F}_{p^f}` pointwise
and preserving the untilt of the uniformizer of $`c` moves elements $`s` of the ring $`S` of $`c`
only modulo $`z \cdot \mu` (with $`z` the element of $`c`): $`z \cdot \mu \mid W(g)(s) - s` (with
$`z` the element of $`c`, $`W(g)` the induced map on Witt vectors). For an endomorphism $`\tau` of
$`\mathcal{O}[C]` whose induced tilt map $`\tau^\flat` ({name}`PreTilt.map` at $`p` and $`\tau`)
fixes $`\mathbb{F}_{p^f}` pointwise and which fixes $`\theta(z)` (with $`z` the element of $`c`),
both $`z \cdot \mu` (with $`z` the element of $`c`) and $`z \cdot \varphi^{-1}(\mu) \cdot E` (with
$`z`, $`E` those of $`c`) divide $`W(\tau^\flat)(s) - s` for all $`s` of the ring $`S` of $`c`.
These divisibility bounds provide the Galois-action and $`B_{\mathrm{dR}}`-filtration estimates
when comparing Kummer chart rings with $`B_{\mathrm{dR}}`.

## Main results

* {forward}`TauCeti.Perfectoid.Chart.z_mul_mu_dvd_map_sub_of_untilt_eq`:
  $`z \cdot \mu \mid W(g)(s) - s` (with $`z` the element of $`c`) on the ring $`S` of $`c`.
* {forward}`TauCeti.Perfectoid.Chart.z_mul_mu_dvd_map_sub`,
  {forward}`TauCeti.Perfectoid.Chart.z_mul_frobeniusEquiv_symm_mu_mul_E_dvd_map_sub`: both
  $`z \cdot \mu` (with $`z` the element of $`c`) and $`z \cdot \varphi^{-1}(\mu) \cdot E` (with
  $`z`, $`E` those of $`c`) divide $`W(\tau^\flat)(s) - s` (with $`\tau^\flat` the tilt map
  {name}`PreTilt.map` of $`\tau`) on the ring $`S` of $`c`.

## Provenance

Adapted from the source's Kummer chart divisibility lemma for the Galois action in
[src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean][KummerChartDeRham] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from $`\mathbb{C}_p` and the Galois action to arbitrary complete nonarchimedean
perfectoid fields $`C` and arbitrary ring endomorphisms.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §3–§4.

[KummerChartDeRham]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped _root_.NormedField Valued
open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]
  {f : ℕ} (c : Chart p 𝒪[C] f)

/-- If an endomorphism $`g` of $`\mathcal{O}[C]^\flat` fixes $`\mathbb{F}_{p^f}` pointwise and
preserves the untilt of {lean}`c.uniformizer`, then $`z \cdot \mu` (with $`z` the element of $`c`)
divides {lean}`WittVector.map g s - s` for every {lean}`s ∈ c.S`. -/
theorem z_mul_mu_dvd_map_sub_of_untilt_eq (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (g : PreTilt (𝒪[C]) p →+* PreTilt (𝒪[C]) p)
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, g x = x)
    (hz : (g c.uniformizer).untilt = c.uniformizer.untilt)
    {s : WittVector p (PreTilt (𝒪[C]) p)} (hs : s ∈ c.S) :
    c.z * mu p ε ∣ WittVector.map g s - s := by
  refine c.dvd_map_sub (WittVector.map g) (fun a ↦ ?_) ?_ hs
  · have hcomp : g.comp (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype =
        (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype := RingHom.ext hconst
    rw [← RingHom.comp_apply, ← WittVector.map_comp, hcomp]
  · rw [c.z_def, map_teichmuller]
    exact PreTilt.teichmuller_mul_mu_dvd_sub_of_untilt_eq ε hε hz

/-- If a ring endomorphism {lean}`τ : 𝒪[C] →+* 𝒪[C]` induces a map on the tilt fixing
$`\mathbb{F}_{p^f}` pointwise and fixes $`\theta(z)` (with $`z` the element of $`c`), then
$`z \cdot \mu` (with $`z` the element of $`c`) divides
{lean}`WittVector.map (PreTilt.map p τ) s - s` for every {lean}`s ∈ c.S`. -/
theorem z_mul_mu_dvd_map_sub (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (τ : 𝒪[C] →+* 𝒪[C])
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta (𝒪[C]) p c.z) = fontaineTheta (𝒪[C]) p c.z)
    {s : WittVector p (PreTilt (𝒪[C]) p)} (hs : s ∈ c.S) :
    c.z * mu p ε ∣ WittVector.map (PreTilt.map p τ) s - s := by
  refine c.z_mul_mu_dvd_map_sub_of_untilt_eq ε hε (PreTilt.map p τ) hconst ?_ hs
  rw [PreTilt.untilt_natural]
  simpa [c.fontaineTheta_z] using hz

/-- If a ring endomorphism {lean}`τ : 𝒪[C] →+* 𝒪[C]` induces a map on the tilt fixing
$`\mathbb{F}_{p^f}` pointwise and fixes $`\theta(z)` (with $`z` the element of $`c`), then
$`z \cdot \varphi^{-1}(\mu) \cdot E` (with $`z`, $`E` those of $`c`) divides
{lean}`WittVector.map (PreTilt.map p τ) s - s` for every {lean}`s ∈ c.S`. -/
theorem z_mul_frobeniusEquiv_symm_mu_mul_E_dvd_map_sub (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (τ : 𝒪[C] →+* 𝒪[C])
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta (𝒪[C]) p c.z) = fontaineTheta (𝒪[C]) p c.z)
    {s : WittVector p (PreTilt (𝒪[C]) p)} (hs : s ∈ c.S) :
    c.z * (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε) * c.E ∣
      WittVector.map (PreTilt.map p τ) s - s := by
  have hdvd : c.z * (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε) * c.E ∣ c.z * mu p ε := by
    rw [mul_assoc, mul_comm ((frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε)) c.E]
    exact mul_dvd_mul_left c.z (c.associated_E_mul_frobeniusEquiv_symm_mu ε hε).dvd
  exact hdvd.trans (c.z_mul_mu_dvd_map_sub ε hε τ hconst hz hs)

end TauCeti.Perfectoid.Chart
