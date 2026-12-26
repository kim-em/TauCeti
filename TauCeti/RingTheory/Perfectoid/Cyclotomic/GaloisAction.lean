/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
public import TauCeti.RingTheory.WittVector.PadicInt

import TauCeti.RingTheory.Perfect.Action
import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on the cyclotomic periods of $`A_{\inf}`

Let $`C` be a complete perfectoid nonarchimedean field of residue characteristic $`p`, with
valuation ring $`O_C`, tilt $`O^\flat = O_C^\flat` and $`A_{\inf} = W(O^\flat)`. Fix
$`\varepsilon \in O^\flat` such that the sharp of $`\varepsilon^{1 / p}` is a primitive $`p`-th root
of unity; then the sharp of $`\varepsilon^{1 / p^n}` is a primitive $`p^n`-th root of unity
$`\zeta_{p^n}` for every $`n`, so $`\varepsilon` is a compatible system of $`p`-power roots of unity
({name}`PreTilt.IsPrimitiveRootSystem`; one exists when $`C` is algebraically closed and $`p \ne 0`
in $`C`, by {name}`PreTilt.exists_isPrimitiveRootSystem`). Let $`\mu = [\varepsilon] - 1` and
$`\tau = [\varepsilon^{1 / p}] - 1` be the cyclotomic periods.

Let a group $`G` act on $`O_C` by ring automorphisms, for instance
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` on the valuation ring of
$`\mathbb{C}_p`, and let $`\chi : G \to \mathbb{Z}_p^x` be the cyclotomic character of the action,
so that $`g (\zeta) = \zeta^{\chi}(g)` for every root of unity $`\zeta` of $`p`-power order. The
group $`G` acts on $`O^\flat` and on $`A_{\inf}`, and:

* $`g(\varepsilon) = \varepsilon^{\chi}(g)`, in the sense that the sharps of the $`p^n`-th roots of
  $`g(\varepsilon)` are those of $`\varepsilon` raised to the power $`\chi(g) \bmod p^n`;
* $`\mu` divides $`g(\mu)`, and $`g(\tau)` is a unit multiple of $`\tau`;
* $`\mu^2` divides $`g(\mu) - \chi(g) \mu`.

For the last statement write $`g(\mu) = [g(\varepsilon)] - 1 = \mu c`. It suffices that
$`\theta(\varphi^j c) = \chi(g)` for every $`j \ge 0`, since the elements killed by every
$`\theta \circ \varphi^j` are the multiples of $`\mu`
({name}`PreTilt.mu_dvd_of_forall_fontaineTheta_iterate_eq_zero`). Approximate $`\chi(g)` by a
natural number $`b` modulo $`p^N`. The sharps of the $`p^N`-th roots of $`g(\varepsilon)` and
$`\varepsilon^b` agree, so $`g(\varepsilon) = \varepsilon^b w^{p^N}` with $`w^\sharp = 1`, hence
$`[w] - 1 = \mu d`. Expanding $`[\varepsilon]^b [w]^{p^N} - 1` with geometric sums gives
$`c = (\sum_{i < b} [\varepsilon]^i) [w]^{p^N} + d \sum_{i < p^N} [w]^i`, and
$`\theta \circ \varphi^j` sends every Teichmüller representative of an element with sharp $`1` to
$`1`, so $`\theta(\varphi^j c) = b + p^N \theta(\varphi^j d) \equiv \chi(g)` modulo $`p^N`. As
$`O_C` is $`p`-adically separated, $`\theta(\varphi^j c) = \chi(g)`.

## Main results

* {forward}`PreTilt.untilt_iterate_frobeniusEquiv_symm_smul`:
  $`g(\varepsilon) = \varepsilon^{\chi}(g)` on the sharps of the $`p^n`-th roots. This holds for a
  group acting on any $`p`-adically complete domain $`A` in place of $`O_C`.
* {forward}`PreTilt.mu_dvd_smul_mu`: $`\mu \mid g(\mu)`.
* {forward}`PreTilt.associated_smul_mu_frobeniusEquiv_symm`: $`g(\tau)` is a unit multiple of
  $`\tau`.
* {forward}`PreTilt.mu_sq_dvd_smul_mu_sub`: $`\mu^2 \mid g(\mu) - \chi(g) \mu`.

## Provenance

The statements {forward}`PreTilt.mu_sq_dvd_smul_mu_sub` and
{forward}`PreTilt.associated_smul_mu_frobeniusEquiv_symm` follow the corresponding lemma of the
source ([src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean][DeRhamPeriods]) and the source's
corresponding statement about $`\tau`
([src/Lib/PadicHodge/PeriodRings/Ainf.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/PadicHodge/PeriodRings/Ainf.lean))
of grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), where they are proved for $`C = \mathbb{C}_p`. The proofs here were written independently of
grh-lean's.

## References

* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994).
* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  148 (1998).

[DeRhamPeriods]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open TauCeti.Perfectoid _root_.WittVector
open scoped NormedField Valued

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {G S : Type*} [Monoid G] [CommRing S] [MulSemiringAction G S]

/-- $`g \cdot \mu(\varepsilon) = \mu(g \cdot \varepsilon)`: the action on Witt vectors moves the
root system. -/
@[simp]
theorem smul_mu (g : G) (ε : S) : g • mu p ε = mu p (g • ε) := by
  rw [mu_eq, mu_eq, smul_sub, smul_teichmuller, smul_one]

end TauCeti.Perfectoid

namespace PreTilt

section Teichmuller

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- $`\theta` sends the image of $`a \in \mathbb{Z}_p` in $`W(A^\flat)` to an element congruent
modulo $`p^N` to {lean}`(a.toZModPow N).val`, the least natural number representing $`a \bmod p^N`.
-/
private theorem natCast_pow_dvd_fontaineTheta_padicIntHom_sub (a : ℤ_[p]) (N : ℕ) :
    (p : A) ^ N ∣ fontaineTheta A p (TauCeti.WittVector.padicIntHom p (PreTilt A p) a) -
      (a.toZModPow N).val := by
  have h : (p : ℤ_[p]) ^ N ∣ a - (a.toZModPow N).val := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, ZMod.natCast_zmod_val, sub_self]
  simpa only [map_pow, map_natCast, map_sub, RingHom.coe_comp, Function.comp_apply] using
    map_dvd ((fontaineTheta A p).comp (TauCeti.WittVector.padicIntHom p (PreTilt A p))) h

variable [IsDomain A] {G : Type*} [Group G] [MulSemiringAction G A]

/-- *$`g(\varepsilon) = \varepsilon^{\chi}(g)`*: for a ring automorphism {lean}`g` of a
{lean}`p`-adically complete domain {lean}`A` with cyclotomic character $`\chi(g)`, the sharp of the
$`p^n`-th root of $`g(\varepsilon)` is the sharp of the $`p^n`-th root of {lean}`ε` raised to the
power $`\chi(g) \bmod p^n`. -/
theorem untilt_iterate_frobeniusEquiv_symm_smul (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) (g : G) (n : ℕ) :
    ((_root_.frobeniusEquiv (PreTilt A p) p).symm^[n] (g • ε)).untilt =
      ((_root_.frobeniusEquiv (PreTilt A p) p).symm^[n] ε).untilt ^
        ((cyclotomicCharacter A p (MulSemiringAction.toRingEquiv G A g)).val.toZModPow n).val := by
  have := (isPrimitiveRootSystem_iff_isPrimitiveRoot.mpr hε).hasEnoughRootsOfUnity
  rw [MulSemiringAction.iterate_frobeniusEquiv_symm_smul, untilt_smul,
    ← MulSemiringAction.toRingEquiv_apply_apply G]
  exact cyclotomicCharacter.spec p _ _ (by
    rw [untilt_iterate_frobeniusEquiv_symm_pow, ε.untilt_eq_one_of_isPrimitiveRoot hε])

end Teichmuller

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]

/-- The key congruence: let $`[y] - 1 = \mu c`. If the sharps of $`y^{1 / p^N}` and of
$`\varepsilon^{b / p^N}` agree, then $`\theta(\varphi^j(c)) \equiv b` modulo $`p^N`. -/
private theorem natCast_pow_dvd_fontaineTheta_iterate_sub (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p)
    {y : PreTilt 𝒪[C] p} {c : WittVector p (PreTilt 𝒪[C] p)} (hc : mu p y = mu p ε * c)
    {N b : ℕ} (hN : ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm^[N] y).untilt =
      ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm^[N] ε).untilt ^ b) (j : ℕ) :
    (p : 𝒪[C]) ^ N ∣
      fontaineTheta 𝒪[C] p ((frobeniusEquiv p (PreTilt 𝒪[C] p))^[j] c) - b := by
  set φ := _root_.frobeniusEquiv (PreTilt 𝒪[C] p) p
  have hε1 := ε.untilt_eq_one_of_isPrimitiveRoot hε
  -- write `y ^ (1 / p ^ N) = ε ^ (b / p ^ N) w` with `w♯ = 1`, so that `y = ε ^ b w ^ (p ^ N)`
  have hεN := IsPrimitiveRootSystem.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm
    (isPrimitiveRootSystem_iff_isPrimitiveRoot.mpr hε) N
  have he : (φ.symm^[N] ε).untilt ^ b ≠ 0 :=
    pow_ne_zero _ (hεN.ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero))
  obtain ⟨w, hw⟩ : (φ.symm^[N] ε) ^ b ∣ φ.symm^[N] y :=
    untilt_dvd_untilt_iff.mp (by rw [map_pow, hN])
  have hw1 : w.untilt = 1 := by
    have h := congrArg untilt hw
    rw [map_mul, map_pow, hN] at h
    exact ((mul_eq_left₀ he).mp h.symm)
  have hy : y = ε ^ b * w ^ p ^ N := by
    rw [← iterate_frobeniusEquiv_symm_pow_p_pow (PreTilt 𝒪[C] p) p y N, hw, mul_pow, ← pow_mul,
      mul_comm b, pow_mul, iterate_frobeniusEquiv_symm_pow_p_pow]
  obtain ⟨d, hd⟩ := mu_dvd_teichmuller_sub_one ε hε hw1
  -- expand `[ε] ^ b [w] ^ (p ^ N) - 1` by geometric sums and cancel `μ`
  have hc' : c = (∑ i ∈ Finset.range b, teichmuller p ε ^ i) * teichmuller p w ^ p ^ N +
      d * ∑ i ∈ Finset.range (p ^ N), teichmuller p w ^ i := by
    refine mul_left_cancel₀ (mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)) ?_
    rw [← hc, hy]
    simp only [mu_eq, map_mul, map_pow] at hd ⊢
    linear_combination (-teichmuller p w ^ p ^ N) * mul_geom_sum (teichmuller p ε) b +
      (∑ i ∈ Finset.range (p ^ N), teichmuller p w ^ i) * hd -
        mul_geom_sum (teichmuller p w) (p ^ N)
  -- `θ ∘ φ ^ j` is a ring homomorphism sending `[ε]` and `[w]` to `1`
  let Φ := (fontaineTheta 𝒪[C] p).comp ((frobeniusEquiv p (PreTilt 𝒪[C] p) :
    WittVector p (PreTilt 𝒪[C] p) →+* WittVector p (PreTilt 𝒪[C] p)) ^ j)
  have hΦ (x) : fontaineTheta 𝒪[C] p ((frobeniusEquiv p (PreTilt 𝒪[C] p))^[j] x) = Φ x := by
    simp [Φ, RingHom.coe_pow]
  have hT : Φ (teichmuller p ε) = 1 := by
    rw [← hΦ, TauCeti.WittVector.fontaineTheta_iterate_frobeniusEquiv_teichmuller, hε1, one_pow]
  have hU : Φ (teichmuller p w) = 1 := by
    rw [← hΦ, TauCeti.WittVector.fontaineTheta_iterate_frobeniusEquiv_teichmuller, hw1, one_pow]
  refine ⟨Φ d, ?_⟩
  rw [hΦ, hc']
  simp only [map_add, map_mul, map_sum, map_pow, hT, hU, one_pow, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
  ring

variable {G : Type*}

/-- $`\mu` divides $`g(\mu)` for every ring endomorphism {lean}`g` of $`O_C`. -/
theorem mu_dvd_smul_mu [Monoid G] [MulSemiringAction G 𝒪[C]] (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p) (g : G) :
    mu p ε ∣ g • mu p ε := by
  rw [smul_mu, mu_eq p (g • ε)]
  exact mu_dvd_teichmuller_sub_one ε hε
    (by rw [untilt_smul, ε.untilt_eq_one_of_isPrimitiveRoot hε, smul_one])

variable [Group G] [MulSemiringAction G 𝒪[C]]

/-- *$`g(\tau)` is a unit multiple of $`\tau`*, where $`\tau = [\varepsilon^{1 / p}] - 1` and
{lean}`g` is a ring automorphism of $`O_C`. -/
theorem associated_smul_mu_frobeniusEquiv_symm (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p) (g : G) :
    Associated (g • mu p ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε))
      (mu p ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) := by
  -- `g(τ) = φ⁻¹(g(μ))` is divisible by `φ⁻¹(μ) = τ` for every `g`, in particular for `g⁻¹`
  have hdvd (h : G) : mu p ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε) ∣
      h • mu p ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε) := by
    rw [mu_eq, ← frobeniusEquiv_symm_mu_eq, ← WittVector.frobeniusEquiv_symm_smul]
    exact map_dvd _ (mu_dvd_smul_mu ε hε h)
  refine associated_of_dvd_dvd ?_ (hdvd g)
  simpa [smul_smul] using map_dvd (MulSemiringAction.toRingHom G _ g) (hdvd g⁻¹)

/-- Let $`[y] - 1 = \mu c`, and $`a \in \mathbb{Z}_p` with $`y = \varepsilon^a` in the sense that
the sharps of the $`p^N`-th roots of {lean}`y` are those of {lean}`ε` raised to the power
$`a \bmod p^N`. Then $`\theta \circ \varphi^j` sends {lean}`c` to {lean}`a` for every $`j`, so
$`\mu` divides $`c - a`. -/
private theorem mu_dvd_sub_padicIntHom (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p)
    {y : PreTilt 𝒪[C] p} {c : WittVector p (PreTilt 𝒪[C] p)} (hc : mu p y = mu p ε * c)
    {a : ℤ_[p]} (ha : ∀ N, ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm^[N] y).untilt =
      ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm^[N] ε).untilt ^ (a.toZModPow N).val) :
    mu p ε ∣ c - TauCeti.WittVector.padicIntHom p (PreTilt 𝒪[C] p) a := by
  refine mu_dvd_of_forall_fontaineTheta_iterate_eq_zero ε hε fun j ↦ ?_
  have hA : (frobeniusEquiv p (PreTilt 𝒪[C] p))^[j] (TauCeti.WittVector.padicIntHom p _ a) =
      TauCeti.WittVector.padicIntHom p _ a := Function.iterate_fixed
    (by rw [WittVector.frobeniusEquiv_apply, TauCeti.WittVector.frobenius_padicIntHom]) j
  rw [iterate_map_sub, hA, map_sub, sub_eq_zero]
  -- `θ (φ ^ j c) ≡ b ≡ θ a` modulo `p ^ N` for every `N`, with `b ∈ ℕ` congruent to `a`
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : 𝒪[C])})).mpr fun N ↦ ?_
  rw [TauCeti.sModEq_span_singleton_pow_iff]
  simpa using dvd_sub (natCast_pow_dvd_fontaineTheta_iterate_sub ε hε hc (ha N) j)
    (natCast_pow_dvd_fontaineTheta_padicIntHom_sub a N)

/-- *$`\mu^2` divides $`g(\mu) - \chi(g) \mu`* for every ring automorphism {lean}`g` of $`O_C`,
where $`\chi(g) \in \mathbb{Z}_p` is its cyclotomic character, acting on $`A_{\inf}` through
the map $`\mathbb{Z}_p \to A_{\inf}` ({name}`TauCeti.WittVector.padicIntHom`). -/
theorem mu_sq_dvd_smul_mu_sub (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p) (g : G) :
    mu p ε ^ 2 ∣ g • mu p ε - TauCeti.WittVector.padicIntHom p (PreTilt 𝒪[C] p)
      (cyclotomicCharacter 𝒪[C] p (MulSemiringAction.toRingEquiv G 𝒪[C] g)) * mu p ε := by
  -- write `g(μ) = μ c`; then `μ` divides `c - χ(g)`
  obtain ⟨c, hc⟩ := mu_dvd_smul_mu ε hε g
  rw [smul_mu] at hc ⊢
  obtain ⟨e, he⟩ := mu_dvd_sub_padicIntHom ε hε hc (untilt_iterate_frobeniusEquiv_symm_smul ε hε g)
  exact ⟨e, by linear_combination hc + mu p ε * he⟩

end PerfectoidField

end PreTilt
