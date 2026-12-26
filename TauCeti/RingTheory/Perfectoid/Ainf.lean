/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Prime elements, adic completeness and radicals in $`A_{\inf}`

Let $`C` be a nontrivially normed ultrametric field whose valuation ring $`O_C` is $`p`-adically
complete with $`p` not a unit, let $`O_C^\flat` be the tilt of $`O_C` and
$`A_{\inf} = W(O_C^\flat)`. Since $`O_C^\flat` is a perfect valuation ring with a rank-one valuation
(through the sharp map), the ideal theory of $`A_{\inf}` is controlled by zeroth Witt coordinates:

* $`p` is a prime element of $`A_{\inf}`, because $`A_{\inf}/(p) \cong O_C^\flat` is a domain; this
  is the case $`R = O_C^\flat` of {name}`WittVector.prime_p_iff_isDomain`.
* If $`p \ne 0` in $`C`, then $`A_{\inf}` is complete and separated for the $`(a, c)`-adic topology
  for any two nonunits $`a` and $`c` ({forward}`PreTilt.isAdicComplete_span_pair_of_not_isUnit`).
  The zeroth Witt coordinates of $`a` and $`c` are comparable for divisibility; if $`\varpi` is the
  one dividing the other, $`O_C^\flat` is $`\varpi`-adically complete, so $`A_{\inf}` is
  $`(p, [\varpi])`-adically complete, and both $`a` and $`c` lie in $`(p, [\varpi])`. This covers,
  for instance, the $`(p, \xi)`-adic and $`(p, \mu)`-adic topologies.
* If $`p \nmid \delta`, every nonunit of $`A_{\inf}` lies in the radical of $`(p, \delta)`
  ({forward}`PreTilt.mem_radical_span_pair_of_not_dvd`): the zeroth Witt coordinate $`\delta_0` is
  nonzero and divides a power $`a_0^n` of the zeroth coordinate of a nonunit $`a`, say
  $`a_0^n = \delta_0 u`, and then $`a^n - \delta [u]` has zeroth coordinate zero, so lies in $`(p)`.

## Main results

* {forward}`PreTilt.isAdicComplete_span_pair_of_not_isUnit`: for nonunits $`a, c` of $`A_{\inf}`,
  $`A_{\inf}` is $`(a, c)`-adically complete.
* {forward}`PreTilt.mem_radical_span_pair_of_not_dvd`: if $`p \nmid \delta`, every nonunit of
  $`A_{\inf}` lies in the radical of $`(p, \delta)`.

## Provenance

The statements follow the source's lemma that $`p` is prime in $`A_{\inf}`, the source's
adic-completeness lemma for the ideal of a pair and
[New.Period.Ainf.mem\_radical\_of\_not\_isUnit][grh-rad] in
[src/Lib/PadicHodge/PeriodRings/Ainf.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/PadicHodge/PeriodRings/Ainf.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where
they are proved for $`C = \mathbb{C}_p`; the proofs here go through zeroth Witt coordinates and the
sharp map instead.

[grh-rad]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L908

## References

* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque 223 (1994).
* X. Caruso, _An introduction to p-adic period rings_ (2019), §2.
-/

public section

namespace PreTilt

open _root_.WittVector
open scoped NormedField Valued

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- *$`A_{\inf}` is complete for the ideal of any two nonunits.* If $`p \ne 0` in {lean}`C`, then
$`A_{\inf} = W(O_C^\flat)` is $`(a, c)`-adically complete and separated for all nonunits {lean}`a`
and {lean}`c`. -/
theorem isAdicComplete_span_pair_of_not_isUnit (hp : (p : C) ≠ 0)
    {a c : WittVector p (PreTilt (𝒪[C]) p)} (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (Ideal.span {a, c}) (WittVector p (PreTilt (𝒪[C]) p)) := by
  rw [isUnit_iff_isUnit_coeff_zero] at ha hc
  rcases ValuationRing.dvd_total (a.coeff 0) (c.coeff 0) with h | h
  · have := isAdicComplete_span_singleton_of_not_isUnit hp ha
    exact isAdicComplete_span_pair_of_dvd_coeff_zero dvd_rfl h
  · have := isAdicComplete_span_singleton_of_not_isUnit hp hc
    exact isAdicComplete_span_pair_of_dvd_coeff_zero h dvd_rfl

/-- *Nonunits of $`A_{\inf}` lie in the radical of $`(p, \delta)` for every {lean}`δ` not divisible
by {lean}`p`.* -/
theorem mem_radical_span_pair_of_not_dvd {δ a : WittVector p (PreTilt (𝒪[C]) p)}
    (hδ : ¬(p : WittVector p (PreTilt (𝒪[C]) p)) ∣ δ) (ha : ¬IsUnit a) :
    a ∈ (Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p)), δ}).radical := by
  have hδ0 : δ.coeff 0 ≠ 0 := fun h ↦
    hδ (Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero δ).mpr h))
  obtain ⟨n, u, hu⟩ :=
    exists_dvd_pow_of_not_isUnit (isUnit_iff_isUnit_coeff_zero.not.mp ha) hδ0
  -- `a ^ n - δ [u]` has zeroth Witt coordinate `a₀ ^ n - δ₀ u = 0`, so it is a multiple of `p`.
  have h : a ^ n - δ * teichmuller p u ∈ Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p))} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, map_mul, map_pow]
    simp only [constantCoeff_apply, teichmuller_coeff_zero, hu, sub_self]
  refine ⟨n, ?_⟩
  rw [← sub_add_cancel (a ^ n) (δ * teichmuller p u)]
  exact add_mem (Ideal.span_mono (by simp) h)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

end PreTilt
