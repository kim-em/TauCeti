/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level
public import TauCeti.RingTheory.WittVector.RegularSequence

import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of the cyclotomic periods

Let $`S` be a perfect domain of characteristic $`p` and $`\varepsilon \ne 1` in $`S`. The cyclotomic
periods $`\mu`, $`\xi`, $`\tilde{\xi} = \varphi(\xi)` and their finite Frobenius products $`\xi_r`
and $`\tilde{\xi}_r` are nonzerodivisors of $`W(S)`, and $`p` is a nonzerodivisor on
$`W(S) / (\xi)`. For a $`p`-adically complete domain $`A` and $`\varepsilon \in A^\flat` such that
the sharp of $`\varepsilon^{1 / p}` is a primitive $`p`-th root of unity, the pairs $`(p, \mu)`,
$`(p, \xi)`, {forward_lean (ns := TauCeti.Perfectoid)}`(p, xiTilde)`, $`(p, \xi_r)` and
$`(p, \tilde{\xi}_r)` for $`r \ge 1` are regular sequences of $`W(A^\flat)`.

Everything is read off from zeroth Witt coordinates: the zeroth coordinate of $`\mu` is
$`\varepsilon - 1 \ne 0`, and the factorizations $`\mu = \xi_r \cdot \varphi^{-r}(\mu)` and
$`\varphi^r(\xi_r) = \tilde{\xi}_r` propagate this to the other periods. Each of them is killed by
$`\theta` or by the shifted map $`\theta \circ \varphi^{-1}`, so it is not a unit.

## Main results

* {forward}`TauCeti.Perfectoid.mu_mem_nonZeroDivisors`,
  {forward}`TauCeti.Perfectoid.xi_mem_nonZeroDivisors`,
  {forward}`TauCeti.Perfectoid.xiLevel_mem_nonZeroDivisors`,
  {forward}`TauCeti.Perfectoid.xiTilde_mem_nonZeroDivisors`,
  {forward}`TauCeti.Perfectoid.xiTildeLevel_mem_nonZeroDivisors`: over a perfect domain the periods
  are nonzerodivisors.
* {forward}`TauCeti.Perfectoid.mk_natCast_mem_nonZeroDivisors_quotient_span_xi`: $`p` is a
  nonzerodivisor on $`W(S) / (\xi)`.
* {forward}`TauCeti.Perfectoid.isWeaklyRegular_natCast_xi`: over any perfect ring $`S` of
  characteristic $`p`, if $`\xi` is regular modulo $`p` in $`W(S)`, then $`[p, \xi]` is a weakly
  regular sequence on $`W(S)`.
* {forward}`TauCeti.Perfectoid.isSMulRegular_xi`: $`\xi` is regular modulo $`p` when
  $`\varepsilon^{1 / p} - 1` is a nonzerodivisor of $`S`.
* {forward}`PreTilt.isRegular_natCast_mu`, {forward}`PreTilt.isRegular_natCast_xi`,
  {forward}`PreTilt.isRegular_natCast_xiTilde`, {forward}`PreTilt.isRegular_natCast_xiLevel`,
  {forward}`PreTilt.isRegular_natCast_xiTildeLevel`: the regular pairs.
* {forward}`PreTilt.prime_xi`: for a complete perfectoid nonarchimedean field $`C`, $`\xi` is a
  prime element of $`A_{\inf} = W(O_C^\flat)`, since it generates the kernel of Fontaine's map onto
  the domain $`O_C`.

## Provenance

The statement of {forward}`PreTilt.prime_xi` follows the source's corresponding theorem on the
primality of $`\xi` in the file src/Lib/PadicHodge/PeriodRings/Ainf.lean of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where it is proved
for $`C = \mathbb{C}_p`.

## References

* Bhatt, Morrow and Scholze, _Integral p-adic Hodge theory_, arXiv:1602.03148v3, Lemma 3.10,
  Proposition 3.17 and Lemma 3.23.
-/

public section

open _root_.WittVector RingTheory.Sequence
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

section Domain

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [IsDomain S] [CharP S p]
  [PerfectRing S p] {ε : S}

omit [PerfectRing S p] in
/-- Over a perfect domain, $`\mu` is a nonzerodivisor of $`W(S)` for $`\varepsilon \ne 1`. -/
theorem mu_mem_nonZeroDivisors (hε : ε ≠ 1) : mu p ε ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (mu_ne_zero p hε)

/-- Over a perfect domain, $`\xi` is a nonzerodivisor of $`W(S)` for $`\varepsilon \ne 1`. -/
theorem xi_mem_nonZeroDivisors (hε : ε ≠ 1) : xi p ε ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (xi_ne_zero p hε)

/-- Over a perfect domain, every finite product $`\xi_r` is a nonzerodivisor of $`W(S)` for
$`\varepsilon \ne 1`. -/
theorem xiLevel_mem_nonZeroDivisors (hε : ε ≠ 1) (r : ℕ) : xiLevel p ε r ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (xiLevel_ne_zero p hε r)

/-- Over a perfect domain, {name}`xiTilde` is a nonzerodivisor of $`W(S)` for $`\varepsilon \ne 1`.
-/
theorem xiTilde_mem_nonZeroDivisors (hε : ε ≠ 1) : xiTilde p ε ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (xiTilde_ne_zero p hε)

/-- Over a perfect domain, every twisted product $`\tilde{\xi}_r` is a nonzerodivisor of $`W(S)` for
$`\varepsilon \ne 1`. -/
theorem xiTildeLevel_mem_nonZeroDivisors (hε : ε ≠ 1) (r : ℕ) :
    xiTildeLevel p ε r ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (xiTildeLevel_ne_zero p hε r)

/-- Over a perfect domain, {lean}`p` is a nonzerodivisor on $`W(S) / (\xi)` for
$`\varepsilon \ne 1`. -/
theorem mk_natCast_mem_nonZeroDivisors_quotient_span_xi (hε : ε ≠ 1) :
    Ideal.Quotient.mk (Ideal.span {xi p ε}) (p : WittVector p S) ∈
      (WittVector p S ⧸ Ideal.span {xi p ε})⁰ :=
  mk_natCast_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (coeff_zero_xi_ne_zero p hε))

end Domain

/-- If $`\xi` is regular modulo {lean}`p` in $`W(S)`, then $`[p, \xi]` is a weakly regular sequence
on $`W(S)`. -/
theorem isWeaklyRegular_natCast_xi (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    [PerfectRing S p] (ε : S)
    (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε)) :
    IsWeaklyRegular (WittVector p S) [(p : WittVector p S), xi p ε] :=
  isWeaklyRegular_pair_of_dvd_mul_left
    WittVector.isRegular_natCast.left.isSMulRegular fun x h ↦
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hξ (by
        dsimp only
        rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact h)))

/-- $`\xi` is regular modulo {lean}`p` when $`\varepsilon^{1 / p} - 1` is a nonzerodivisor of
{lean}`S`. Under $`W(S) / p \simeq_{+*} S` the image of $`\xi` is
$`\sum_{j < p} \varepsilon^{j / p}`, and multiplying it by $`\varepsilon^{1 / p} - 1` gives
$`(\varepsilon^{1 / p} - 1)^p`. -/
theorem isSMulRegular_xi (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    [PerfectRing S p] (ε : S)
    (hε : (_root_.frobeniusEquiv S p).symm ε - 1 ∈ nonZeroDivisors S) :
    IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)})
      (xi p ε) := by
  set x := (_root_.frobeniusEquiv S p).symm ε
  have hc : constantCoeff (xi p ε) = ∑ j ∈ Finset.range p, x ^ j := by
    simp only [xi_eq, map_sum, map_pow]
    simp [x, teichmuller_coeff_zero]
  have hmem : ∑ j ∈ Finset.range p, x ^ j ∈ nonZeroDivisors S := by
    have h : (x - 1) * ∑ j ∈ Finset.range p, x ^ j = (x - 1) ^ p := by
      rw [mul_geom_sum, sub_pow_char, one_pow]
    exact (mul_mem_nonZeroDivisors.mp (h ▸ pow_mem hε p)).2
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hab
  have h : constantCoeff (xi p ε * a) = constantCoeff (xi p ε * b) :=
    congrArg (quotientPEquiv (p := p) (k := S)) hab
  rw [map_mul, map_mul, hc, mul_cancel_left_mem_nonZeroDivisors hmem] at h
  exact (quotientPEquiv (p := p) (k := S)).injective h

end TauCeti.Perfectoid

namespace PreTilt

open TauCeti.Perfectoid

section RegularPairs

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- In the tilt of a domain, $`\xi` is regular modulo {lean}`p` if the inverse Frobenius
of {lean}`ε` does not untilt to one. -/
theorem isSMulRegular_xi_of_untilt_ne_one (ε : PreTilt A p)
    (hε : untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε) :=
  isSMulRegular_xi p ε (mem_nonZeroDivisors_of_ne_zero
    (sub_ne_zero.mpr fun h ↦ hε (by rw [h, map_one])))

/-- *The regular pair $`(p, \mu)`.* -/
theorem isRegular_natCast_mu (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), mu p ε] :=
  isRegular_natCast_cons_singleton_of_map_eq_zero _
    (mem_nonZeroDivisors_of_ne_zero (coeff_zero_mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)))
    (fontaineTheta A p) (fontaineTheta_mu_eq_zero ε (ε.untilt_eq_one_of_isPrimitiveRoot hε))

/-- *The regular pair $`(p, \xi)`.* -/
theorem isRegular_natCast_xi (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), xi p ε] :=
  isRegular_natCast_cons_singleton_of_map_eq_zero _
    (mem_nonZeroDivisors_of_ne_zero (coeff_zero_xi_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)))
    (fontaineTheta A p) (fontaineTheta_xi_eq_zero ε hε)

/-- *The regular pairs $`(p, \xi_r)`*, for $`r \ge 1`. -/
theorem isRegular_natCast_xiLevel (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) {r : ℕ} (hr : 1 ≤ r) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), xiLevel p ε r] := by
  refine isRegular_natCast_cons_singleton_of_map_eq_zero _ (mem_nonZeroDivisors_of_ne_zero
    (coeff_zero_xiLevel_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε) r)) (fontaineTheta A p) ?_
  obtain ⟨c, hc⟩ := xi_dvd_xiLevel p ε hr
  rw [hc, map_mul, fontaineTheta_xi_eq_zero ε hε, zero_mul]

/-- *The regular pair {lean}`(p, xiTilde)`.* -/
theorem isRegular_natCast_xiTilde (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), xiTilde p ε] := by
  refine isRegular_natCast_cons_singleton_of_map_eq_zero _ (mem_nonZeroDivisors_of_ne_zero ?_)
    (TauCeti.WittVector.fontaineThetaShifted A p 1) (fontaineThetaShifted_one_xiTilde_eq_zero ε hε)
  rw [xiTilde_eq, WittVector.frobeniusEquiv_apply, coeff_frobenius_charP]
  exact pow_ne_zero p (coeff_zero_xi_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε))

/-- *The regular pairs $`(p, \tilde{\xi}_r)`*, for $`r \ge 1`. -/
theorem isRegular_natCast_xiTildeLevel (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) {r : ℕ} (hr : 1 ≤ r) :
    IsRegular (WittVector p (PreTilt A p))
      [(p : WittVector p (PreTilt A p)), xiTildeLevel p ε r] := by
  refine isRegular_natCast_cons_singleton_of_map_eq_zero _ (mem_nonZeroDivisors_of_ne_zero ?_)
    (TauCeti.WittVector.fontaineThetaShifted A p 1) ?_
  · rw [← iterate_frobeniusEquiv_xiLevel, WittVector.frobeniusEquiv_apply, iterate_frobenius_coeff]
    exact pow_ne_zero _ (coeff_zero_xiLevel_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε) r)
  · obtain ⟨c, hc⟩ := xiTilde_dvd_xiTildeLevel p ε hr
    rw [hc, map_mul, fontaineThetaShifted_one_xiTilde_eq_zero ε hε, zero_mul]

end RegularPairs

section PerfectoidField

open scoped NormedField Valued

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- *$`\xi` is a prime element of $`A_{\inf}`.* For a complete perfectoid nonarchimedean field
{lean}`C` and $`\varepsilon \in O_C^\flat` such that the sharp of $`\varepsilon^{1 / p}` is a
primitive {lean}`p`-th root of unity, the cyclotomic period $`\xi` generates the kernel of
Fontaine's map onto the domain $`O_C`.
-/
theorem prime_xi (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    Prime (xi p ε) := by
  rw [← Ideal.span_singleton_prime (xi_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)),
    ← ker_fontaineTheta_eq_span_xi ε hε]
  exact RingHom.ker_isPrime _

end PerfectoidField

end PreTilt
